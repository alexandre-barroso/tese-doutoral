loadTree[path_] := Module[{t, records, nodes, children, walk},
 t = Rest[Import[StringReplace[path, ".json" -> ".csv"], "CSV", CharacterEncoding -> "UTF-8"]];
 records = (ToString /@ #) & /@ t;
 nodes = Association[(#[[1]] -> #) & /@ records];
 children = GroupBy[Rest[records], #[[2]] &];
 walk[id_] := Module[{r = nodes[id], kids, value},
  kids = Lookup[children, id, {}]; value = StringDrop[r[[5]], 2];
  Switch[StringDrop[r[[4]], 2], "dict", Association[(StringDrop[#[[3]], 2] -> walk[#[[1]]]) & /@ kids],
   "list", walk[#[[1]]] & /@ kids, "str", value, "int", If[StringStartsQ[value, "-"], -FromDigits[StringDrop[value, 1]], FromDigits[value]],
   "bool", value == "1", "null", Null, _, Print[InputForm[{"INVALID_CSV_TYPE", path, r}]]; Exit[1]]
 ]; walk["0"]
];
