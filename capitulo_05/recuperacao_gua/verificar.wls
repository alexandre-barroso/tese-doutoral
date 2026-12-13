ClearAll[check, checks, integer, rational, vector, mat, load];
checks = {};
check[name_, value_] := If[TrueQ[value], AppendTo[checks, <|"label" -> name, "status" -> "PASS"|>], Print[InputForm[<|"label" -> name, "status" -> "FAIL", "obtained" -> value|>]]; Exit[1]];
integer[s_String] := If[StringStartsQ[s, "-"], -FromDigits[StringDrop[s, 1]], FromDigits[s]];
rational[x_Integer] := x;
rational[s_String] := If[StringMatchQ[s, RegularExpression["-?[0-9]+(/[1-9][0-9]*)?"]], With[{parts = StringSplit[s, "/"]}, If[Length[parts] == 1, integer[First[parts]], integer[First[parts]]/integer[Last[parts]]]], Print["INVALID_RATIONAL"]; Exit[1]];
rational[x_] := (Print[InputForm[{"INVALID_RATIONAL_TYPE", x}]]; Exit[1]);
vector[v_List] := rational /@ v;
mat[v_List] := vector /@ v;
check["parser/racionais", vector[{1, "-1/8", "0", "12"}] === {1, -1/8, 0, 12}];
check["instrumento/determinante-permutacao", Det[{{0, 1/2}, {3, 4}}] === -3/2];
check["instrumento/posto-singular", MatrixRank[{{1, 2}, {2, 4}}] === 1];
Get[FileNameJoin[{DirectoryName[$InputFileName], "csv_tree.wl"}]];
root = FileNameJoin[{DirectoryName[$InputFileName], "dados"}];
names = {"gua_fibras/matriz.json", "gua_fibras/fatoracao.json", "gua_fibras/menor_posto_total.json", "gua_fibras/candidatos.json", "gua_recuperacao/compilacao15/fibras_compiladas.json", "gua_recuperacao/compilacao15/grupos.json", "gua_recuperacao/construcao14/linhas14.json", "gua_recuperacao/construcao14/certificado_formal.json", "gua_recuperacao/construcao14/tipos_e_zero.json"};
load[name_] := loadTree[FileNameJoin[{root, name}]];
data = load[names[[1]]];
factor = load[names[[2]]];
minor = load[names[[3]]];
jmat = mat[data["matrix"]];
bmat = mat[factor["B"]];
rmat = mat[factor["R"]];
check["gua/posto/dimensoes", Dimensions[jmat] === {156, 54} && Dimensions[bmat] === {156, 14} && Dimensions[rmat] === {14, 54}];
check["gua/posto/fatoracao", jmat === bmat . rmat];
selected = jmat[[minor["row_indices"] + 1, minor["column_indices"] + 1]];
check["gua/posto/menor-ligado", selected === mat[minor["rational_matrix"]]];
check["gua/posto/determinante", Det[selected] === rational[minor["determinant"]] === 1/134217728];
check["gua/posto/inteiro", Det[mat[minor["integer_matrix"]]] === rational[minor["integer_determinant"]] === 1048576];
check["gua/posto/eliminacao", MatrixRank[jmat] === 14];
check["gua/posto/controle-negativo", Det[ReplacePart[selected, 1 -> selected[[2]]]] === 0];
states = load[names[[4]]];
fibers = load[names[[5]]];
groups = load[names[[6]]];
rowData = load[names[[7]]];
formal = load[names[[8]]];
zero = load[names[[9]]];
rows = rowData["rows"];
stateMap = AssociationThread[Lookup[states, "index"], states];
rowMap = AssociationThread[Lookup[rows, "surface"], rows];
check["gua/compilacao/cardinalidades", Length[states] == Length[stateMap] == 169 && Length[fibers] == Length[rows] == Length[rowMap] == 157];
weights = {"MAX", "IDENT_ATR", "IDENT_QUAL", "IDENT_NUC", "H", "A", "GL", "D", "INITIAL_FEATURE"};
rest = {2, 3, 4, 5, 6, 7, 9};
tstar = ReplacePart[ConstantArray[0, 16], {1 -> 1, 8 -> -1/2, 10 -> 1, 16 -> 1}];
common = ReplacePart[ConstantArray[0, 16], {8 -> -1, 10 -> 2, 11 -> 1, 12 -> 1, 13 -> 1, 14 -> 1, 15 -> 1}];
check["gua/compilacao/t-star", vector[formal["translation_t_star"]] === tstar];
check["gua/compilacao/comum", vector[formal["common_cost_difference"]] === common];
check["gua/compilacao/origem", formal["origin"] === Join[{"log(2)"}, ConstantArray["0", 13]] && zero["translation_fixes_zero"] === False];
covered = {};
types = {};
Do[
  Module[{v = vector[state["vector"]], on = state["old_new"]},
    check["gua/vetor/" <> ToString[state["index"]], Length[v] == 9 && Min[v] >= 0 && v === ((rational[on[#][[1]]] + rational[on[#][[2]]]/8) & /@ weights)]
  ],
  {state, states}
];
Do[
  Module[{surface = fiber["surface"], ids = fiber["members"], vs, mean, incidence, row, line, kval, nu, expanded, original, difference, delta, group},
    row = rowMap[surface];
    vs = vector /@ Lookup[Lookup[stateMap, ids], "vector"];
    mean = Total[vs]/Length[vs];
    incidence = vector[fiber["incidence"]];
    line = vector[row["line"]];
    kval = mean[[1]];
    nu = Length[ids];
    covered = Join[covered, ids];
    AppendTo[types, kval];
    check["gua/fibra/" <> surface, MemberQ[{1, 2}, nu] && Length[DeleteDuplicates[ids]] == nu && mean === vector[fiber["mean"]] && row["members"] === ids && AllTrue[Lookup[Lookup[stateMap, ids], "surface"], # === surface &]];
    check["gua/tipo/" <> surface, MemberQ[{0, 1, 2}, kval] && mean[[8]] == 1 - kval/2 && Equivalent[kval == 1, nu == 2] && row["nu"] == nu && rational[row["beta"]] == nu 2^kval];
    check["gua/linha/" <> surface, line === Join[{kval}, mean[[rest]], {2 - kval - incidence[[1]]}, 1 - Rest[incidence]] && Min[line] >= 0];
    If[nu == 2,
      group = fiber["group"];
      delta = (vs[[1]] - vs[[2]])/2;
      check["gua/grupo/" <> surface, incidence === UnitVector[6, group + 1] && MemberQ[{vector[groups[[group + 1]]["delta"]], -vector[groups[[group + 1]]["delta"]]}, delta]],
      check["gua/unitaria/" <> surface, incidence === ConstantArray[0, 6]]
    ];
    expanded = kval tstar;
    Do[expanded[[rest[[q]]]] += line[[q + 1]], {q, 7}];
    Do[expanded[[q + 9]] += line[[q + 8]], {q, 6}];
    original = Join[mean, -incidence, {0}];
    difference = expanded - original - kval UnitVector[16, 16];
    check["eq:gua-fator14/" <> surface, difference === common]
  ],
  {fiber, fibers}
];
check["gua/particao-integral", Sort[covered] === Range[0, 168]];
check["gua/particao-tipos", Counts[types] === <|2 -> 1, 1 -> 12, 0 -> 144|>];
check["gua/massa-zero", Total[Lookup[rows, "nu"]] == rational[zero["normalizer_at_zero"]] == 169];
Print[InputForm[<|"status" -> "PASS", "count" -> Length[checks], "matrix_rank" -> 14, "formal_identities" -> 157|>]];
Exit[0];
