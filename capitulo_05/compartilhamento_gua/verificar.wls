ClearAll[check, checks, integer, rational, vec, generate, pos, high, mid, quality, pairs];
checks = {};
check[name_, value_] := If[TrueQ[value], AppendTo[checks, <|"label" -> name, "status" -> "PASS"|>], Print[InputForm[<|"label" -> name, "status" -> "FAIL", "obtained" -> value|>]]; Exit[1]];
integer[s_String] := If[StringStartsQ[s, "-"], -FromDigits[StringDrop[s, 1]], FromDigits[s]];
rational[x_Integer] := x;
rational[s_String] := If[StringMatchQ[s, RegularExpression["-?[0-9]+(/[1-9][0-9]*)?"]], With[{parts = StringSplit[s, "/"]}, If[Length[parts] == 1, integer[First[parts]], integer[First[parts]]/integer[Last[parts]]]], Print["INVALID_RATIONAL"]; Exit[1]];
rational[x_] := (Print[InputForm[{"INVALID_RATIONAL_TYPE", x}]]; Exit[1]);
vec[v_List] := rational /@ v;
pos[v_] := MemberQ[{"e", "i", "o", "u"}, v];
high[v_] := MemberQ[{"i", "\:026a", "u", "\:028a"}, v];
mid[v_] := MemberQ[{"e", "\:025b", "o", "\:0254"}, v];
pairs = <|"a" -> {"a"}, "e" -> {"e", "\:025b"}, "\:025b" -> {"e", "\:025b"}, "o" -> {"o", "\:0254"}, "\:0254" -> {"o", "\:0254"}, "i" -> {"i", "\:026a"}, "\:026a" -> {"i", "\:026a"}, "u" -> {"u", "\:028a"}, "\:028a" -> {"u", "\:028a"}|>;
quality[v_] := First[First[Position[{{"a"}, {"e", "\:025b"}, {"o", "\:0254"}, {"i", "\:026a"}, {"u", "\:028a"}}, x_List /; MemberQ[x, v], {1}]]];
check["instrumento/IPA", Sort[First[ToCharacterCode[#]] & /@ Keys[pairs]] === Sort[{97, 101, 603, 111, 596, 105, 618, 117, 650}]];
Get[FileNameJoin[{DirectoryName[$InputFileName], "csv_tree.wl"}]];
repo = DirectoryName[$InputFileName];
cert = loadTree[FileNameJoin[{repo,"certificado.csv"}]];
raw = loadTree[FileNameJoin[{repo,"candidatos.csv"}]];
rawByID = AssociationThread[Lookup[raw, "id"], raw];
check["fontes/cobertura", Length[raw] == Length[rawByID] == 452];
generate[case_, spec_] := Module[{org, phases, options, candidates, n, result},
  org = Flatten[MapIndexed[Function[{entries, ix}, (<|"word" -> First[ix], "before" -> #[[1]], "input" -> #[[2]]|> & /@ entries)], spec["words"]], 1];
  n = Length[org];
  phases = spec["phrases"][[Lookup[org, "word"]]];
  options = pairs[#] & /@ Lookup[org, "input"];
  Do[If[org[[i]]["word"] != org[[i + 1]]["word"] && phases[[i]] == phases[[i + 1]] && org[[i + 1]]["before"] == "" && mid[org[[i]]["input"]] && mid[org[[i + 1]]["input"]], options[[i]] = {"e", "\:025b", "o", "\:0254"}], {i, n - 1}];
  candidates = Tuples[options];
  check[case <> "/produto", Length[candidates] == spec["count"]];
  result = Table[
    Module[{atr, qual, containing, lost, grad, harmonic, hiatus = 0, initial, sharing, alternative, surface, v, selected, r, l, eligible, boundaryIndices},
      atr = Split[Range[n], phases[[#1]] == phases[[#2]] && pos[vowels[[#1]]] == pos[vowels[[#2]]] &];
      qual = Split[Range[n], phases[[#1]] == phases[[#2]] && quality[vowels[[#1]]] == quality[vowels[[#2]]] &];
      containing = Table[First[Select[atr, MemberQ[#, i] &]], {i, n}];
      lost = Select[Range[n], pos[org[[#]]["input"]] && !pos[vowels[[#]]] &];
      grad = Total[(1 - 1/Length[containing[[#]]]) & /@ lost];
      harmonic = ConstantArray[0, 4];
      boundaryIndices = Select[Range[n - 1], org[[#]]["word"] != org[[# + 1]]["word"] &];
      Do[
        l = i; r = i + 1; eligible = phases[[l]] == phases[[r]];
        If[eligible && !pos[vowels[[l]]] && pos[vowels[[r]]], harmonic[[Length[containing[[r]]]]] += 1];
        If[eligible && org[[r]]["before"] == "" && !high[vowels[[l]]] && !high[vowels[[r]]] && vowels[[l]] != vowels[[r]], hiatus += 1],
        {i, boundaryIndices}
      ];
      initial = Count[Table[org[[i]]["before"] == "" && (i == 1 || org[[i - 1]]["word"] != org[[i]]["word"]) && org[[i]]["input"] != vowels[[i]], {i, n}], True];
      sharing = Total[(Max[0, Length[DeleteDuplicates[Lookup[org[[#]], "word"]]] - 2]) & /@ atr];
      alternative = Total[(If[AnyTrue[Lookup[org[[#]], "input"], pos], Max[0, Length[DeleteDuplicates[Lookup[org[[#]], "word"]]] - 2], 0]) & /@ atr];
      v = Join[harmonic, {Count[Table[!pos[org[[i]]["input"]] && pos[vowels[[i]]], {i, n}], True], Length[lost], grad, initial, hiatus, sharing}];
      selected = Select[raw, #["case"] == case && #["vowels"] === vowels &];
      If[Length[selected] != 1, Print[InputForm[<|"case" -> case, "vowels" -> vowels, "options" -> options, "origins" -> org|>]]];
      check[case <> "/tupla-unica", Length[selected] == 1];
      r = First[selected];
      check[r["id"] <> "/origens", Lookup[r["origins"], "input"] === Lookup[org, "input"] && Lookup[r["origins"], "before"] === Lookup[org, "before"] && Lookup[r["origins"], "word"] + 1 === Lookup[org, "word"] && r["phrases"] === spec["phrases"]];
      check[r["id"] <> "/opcoes", And @@ MapThread[Sort[#1] === Sort[#2] &, {Lookup[r["origins"], "options"], options}]];
      check[r["id"] <> "/ATR-maximo", r["ATR_nodes"] + 1 === atr];
      check[r["id"] <> "/qualidade-maxima", r["other_nodes"] + 1 === qual];
      surface = Table[StringJoin[Table[If[org[[i]]["word"] == word, org[[i]]["before"] <> vowels[[i]], ""], {i, n}]], {word, Length[spec["words"]]}];
      check[r["id"] <> "/observador", r["surface"] === surface && r["correct"] === (vowels === spec["target"])];
      check[r["id"] <> "/custos", vec[Lookup[r, {"Id-", "L+", "Id+g", "Id#V", "Hiato", "S"}]] === v[[5 ;; 10]] && rational[r["LATR"]] == v[[5]] + v[[6]] && Table[Total[Values[KeySelect[r["H_histogram"], ToString[#] == ToString[k] &]]], {k, 4}] === harmonic];
      <|"id" -> r["id"], "case" -> case, "vowels" -> vowels, "vector" -> v, "alternative" -> alternative, "correct" -> (vowels === spec["target"])|>
    ],
    {vowels, candidates}
  ];
  result
];
rows = Flatten[KeyValueMap[generate, cert["specs"]], 1];
byID = AssociationThread[Lookup[rows, "id"], rows];
check["gerador/total", Length[rows] == Length[byID] == 452];
targets = Association[Table[case -> First[Select[rows, #["case"] == case && TrueQ[#["correct"]] &]], {case, Keys[cert["specs"]]}]];
delta[id_] := byID[id]["vector"] - targets[byID[id]["case"]]["vector"];
Do[
  ordered = SortBy[Select[rows, #["case"] == case &], (Boole[pos[#]] & /@ If[case == "U", #["vowels"], Rest[#["vowels"]]]) &];
  check["tabela-completa/" <> case, Lookup[ordered, "vector"] === (vec /@ cert["tables"][case])],
  {case, {"I", "J", "U"}}
];
Do[
  ordered = SortBy[Select[rows, #["case"] == case && #["vector"][[8 ;; 9]] === {0, 0} &], (Boole[pos[#]] & /@ #["vowels"][[{2, 5, 6}]]) &];
  check["tabela-central/" <> case, (delta[#["id"]] & /@ ordered) === (vec /@ cert["tables"][case <> "_central"])],
  {case, {"A", "D"}}
];
Do[check["python/ligacao/" <> row["id"], byID[row["id"]]["vector"] === vec[row["vector"]] ], {row, cert["rows"]}];
bases = Association[KeyValueMap[(check["base/" <> #1, delta[#2["id"]] === vec[#2["vector"]]]; #1 -> delta[#2["id"]]) &, cert["basis"]]];
Do[
  Module[{weights = vec[row["multipliers"]], residual = vec[row["residual"]], combined},
    combined = Total[MapThread[#1 bases[#2] &, {weights, row["basis"]}]] + residual;
    check["dominacao/" <> row["id"], Min[weights] >= 0 && Max[weights] > 0 && Min[residual] >= 0 && combined === delta[row["id"]]]
  ],
  {row, cert["dominance"]}
];
check["dominacao/cobertura", Length[cert["dominance"]] == 294];
Do[
  Module[{group = cert["groups"][name], indicators = FromDigits /@ Characters[name]},
    check["maximo/grupo/" <> name, Length[group] == Lookup[<|"10" -> 16, "01" -> 48, "11" -> 48|>, name]];
    Do[check["maximo/ligacao/" <> row["id"], delta[row["id"]] === ReplacePart[ConstantArray[0, 10], {8 -> indicators[[1]], 9 -> indicators[[2]]}] - vec[row["bound"]]], {row, group}]
  ],
  {name, {"10", "01", "11"}}
];
xids = Lookup[Select[rows, MemberQ[{"T1", "T2", "I", "A", "D", "J"}, #["case"]] && !TrueQ[#["correct"]] &], "id"];
proofIDs = Join[Lookup[cert["dominance"], "id"], Flatten[Lookup[#, "id"] & /@ Values[cert["groups"]]]];
check["X/406-sem-sobras", Sort[xids] === Sort[proofIDs] && Length[DeleteDuplicates[proofIDs]] == 406];
zero = ConstantArray[0, 10];
fvec = ReplacePart[zero, 5 -> 1];
bvec = ReplacePart[zero, 10 -> 1];
qvec = ReplacePart[zero, 9 -> 1];
nrows = Select[rows, #["case"] == "N" &];
negative = Select[nrows, !AnyTrue[#["vowels"], pos] &];
positive = Select[nrows, AnyTrue[#["vowels"], pos] &];
check["N/particao", Length[negative] == 2 && Length[positive] == 30 && Sort[Lookup[negative, "vector"]] === Sort[{bvec, bvec + qvec}]];
check["N/limite-F", AllTrue[positive, Min[#["vector"] - fvec] >= 0 &] && byID[cert["N"]["focal"]]["vector"] === fvec];
check["U/separado", Length[Select[rows, #["case"] == "U" &]] == 8 && !AnyTrue[xids, StringStartsQ[#, "U:"] &]];
weights = {z1, z2, z3, z4, ff, kk, gg, pp, qq, bb};
cone = And @@ Thread[weights >= 0];
nmargins = (# ["vector"] - bvec) . weights & /@ Select[nrows, !TrueQ[#["correct"]] &];
check["N/fraco", Reduce[cone && Xor[And @@ Thread[nmargins >= 0], bb <= ff], weights, Reals] === False];
check["N/estrito", Reduce[cone && Xor[And @@ Thread[nmargins > 0], bb < ff && qq > 0], weights, Reals] === False];
umargins = (# ["vector"] - bvec) . weights & /@ Select[rows, #["case"] == "U" && !TrueQ[#["correct"]] &];
check["U/estrito", Reduce[cone && Xor[And @@ Thread[umargins > 0], bb < ff], weights, Reals] === False];
check["maximo/lema-binario", Reduce[Xor[pp > Max[a0, a1], pp > a0 && pp > a1], {pp, a0, a1}, Reals] === False];
check["maximo/nao-truncar", Max[-2, -1] == -1 && 0 > Max[-2, -1] && !(0 > Max[0, -2, -1])];
check["maximo/pq-sem-circularidade", AllTrue[Flatten[Values[cert["groups"]], 1], vec[#["bound"]][[8 ;; 9]] === {0, 0} &]];
check["maximo/completamento-pq", Reduce[base0 >= 0 && ta >= 0 && td >= 0 && (base0 + 1 + Max[ta, td] <= ta || base0 + 1 + Max[ta, td] <= td), {base0, ta, td}, Reals] === False];
linearWeights = weights /. {z1 -> hn, z2 -> hn/2, z3 -> hn/3, z4 -> hn/4};
linearCone = hn >= 0 && ff >= 0 && kk >= 0 && gg >= 0 && bb >= 0;
ciBasis = {"C/F", "C/kappa", "C/z1", "C/z3", "C/loss", "C/z2", "I/0011", "I/1111", "I/0010", "I/0001", "I/1001", "I/1101"};
ciRegion = And @@ ((bases[#] . linearWeights > 0) & /@ ciBasis);
rzero = ff > 0 && hn > 6 ff && kk > hn/3 - ff && kk + gg/2 > hn/3 && bb > hn/3 - ff;
check["linear/R0-derivado-do-gerador", Reduce[linearCone && Xor[ciRegion, rzero], {hn, ff, kk, gg, bb}, Reals] === False];
adRegion = And @@ ((bases[#] . linearWeights > 0) & /@ {"A/lower", "A/upper", "D/z2", "D/z3", "D/fb"});
check["linear/AD-sem-condicao-oculta", Reduce[linearCone && rzero && Xor[adRegion, gg < 4 ff], {hn, ff, kk, gg, bb}, Reals] === False];
check["linear/projecao-apos-completar-pq", Resolve[ForAll[{bb, gg}, Equivalent[Exists[{hn, kk}, (linearCone && rzero && gg < 4 ff) /. ff -> 1], bb > 1 && 0 <= gg < 4]], Reals]];
check["linear/simetrica-vazia", Reduce[linearCone && rzero && kk <= ff, {hn, ff, kk, gg, bb}, Reals] === False];
check["S/alternativo", AllTrue[Select[rows, #["case"] != "U" &], #["alternative"] == If[#["case"] == "N", 0, Last[#["vector"]]] &]];
stable = cert["stability"];
stableNorms = {};
stableMargins = {};
Do[
  vv = delta[row["id"]];
  reduced = Join[{Total[Table[vv[[i]]/i^2, {i, 4}]]}, vv[[5 ;; 10]]];
  norm = Total[Abs[reduced]];
  margin = reduced . vec[stable["point"]];
  AppendTo[stableNorms, norm]; AppendTo[stableMargins, margin];
  check["estabilidade/" <> row["id"], reduced === vec[row["coefficients"]] && norm === rational[row["norm_l1"]] && margin === rational[row["margin"]]],
  {row, stable["rows"]}
];
check["estabilidade/437", Sort[Lookup[stable["rows"], "id"]] === Sort[Lookup[Select[rows, MemberQ[{"T1", "T2", "I", "A", "D", "J", "N"}, #["case"]] && !TrueQ[#["correct"]] &], "id"]]];
check["estabilidade/delta-norma-raio", Min[stableMargins] === rational[stable["minimum_margin"]] === 1/6 && Max[stableNorms] === rational[stable["maximum_l1"]] && rational[stable["radius"]] === Min[stableMargins]/(2 Max[stableNorms])];
check["estabilidade/termo-linear", Reduce[eps >= 0 && coefficient >= 0 && -eps <= perturbation <= eps && Abs[coefficient perturbation] > coefficient eps, {eps, coefficient, perturbation}, Reals] === False];
check["estabilidade/limite-margem", Reduce[ddelta > 0 && maxnorm > 0 && 0 <= rownorm <= maxnorm && 0 <= eps < ddelta/(2 maxnorm) && ddelta - rownorm eps <= ddelta/2, {ddelta, maxnorm, rownorm, eps}, Reals] === False];
Print[InputForm[<|"status" -> "PASS", "checks" -> Length[checks], "canonical_candidates" -> Length[rows], "X_comparisons" -> 406, "dominance" -> 294, "maximum_groups" -> {16, 48, 48}, "N_partition" -> {2, 30}|>]];
Exit[0];
