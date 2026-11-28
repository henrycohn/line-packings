module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0028
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0029
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0030
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0031
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0006

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a1120 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0028.g1120 ⟨trivial, a1119, trivial⟩

theorem a1121 : GoodAt (mkPar 11 4) tab11 [1, 3, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0028.g1121 ⟨trivial, a1120, trivial⟩

theorem a1122 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0028.g1122 ⟨a1121, a1118, trivial⟩

theorem a1123 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0028.g1123 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1124 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0028.g1124 ⟨a1123, trivial, trivial⟩

theorem a1125 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0028.g1125 ⟨trivial, a1124, trivial⟩

theorem a1126 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0028.g1126 ⟨trivial, a1125, trivial, trivial⟩

theorem a1127 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0028.g1127 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1128 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0028.g1128 ⟨trivial, trivial, trivial, a1127, trivial⟩

theorem a1129 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0028.g1129 ⟨a1128, trivial, trivial⟩

theorem a1130 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0028.g1130 ⟨trivial, trivial, trivial⟩

theorem a1131 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0028.g1131 ⟨a1130, a1129, trivial⟩

theorem a1132 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0028.g1132 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1133 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0028.g1133 ⟨trivial, a1132, trivial⟩

theorem a1134 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0028.g1134 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1135 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0028.g1135 ⟨a1134, a1133, trivial, trivial⟩

theorem a1136 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0028.g1136 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1137 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0028.g1137 ⟨a1136, a1135, trivial⟩

theorem a1138 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0028.g1138 ⟨trivial, trivial, trivial, trivial⟩

theorem a1139 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0028.g1139 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a1138, trivial⟩

theorem a1140 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 14 Block0028.g1140 ⟨a1139, trivial, trivial, trivial, a1137, trivial⟩

theorem a1141 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0028.g1141 ⟨a1140, a1131, trivial⟩

theorem a1142 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0028.g1142 ⟨trivial, a1141, trivial⟩

theorem a1143 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 3, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0028.g1143 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1144 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 3, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0028.g1144 ⟨trivial, a1143, trivial⟩

theorem a1145 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 3, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0028.g1145 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1146 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 3, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0028.g1146 ⟨trivial, trivial, trivial, trivial, trivial, a1145, trivial⟩

theorem a1147 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0028.g1147 ⟨a1146, a1144, trivial, trivial⟩

theorem a1148 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0028.g1148 ⟨trivial, a1147, trivial⟩

theorem a1149 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 3, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0028.g1149 ⟨trivial, trivial, trivial⟩

theorem a1150 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 11 Block0028.g1150 ⟨trivial, a1149, trivial, trivial, trivial⟩

theorem a1151 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0028.g1151 ⟨trivial, a1150, trivial⟩

theorem a1152 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 3, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0028.g1152 ⟨trivial, trivial, trivial, trivial⟩

theorem a1153 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 3, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0028.g1153 ⟨trivial, a1152, trivial⟩

theorem a1154 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 94 Block0028.g1154 ⟨trivial, a1153, trivial, trivial, trivial, trivial, a1151, trivial⟩

theorem a1155 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0028.g1155 ⟨a1154, a1148, trivial⟩

theorem a1156 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 3, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0028.g1156 ⟨trivial, trivial, trivial, trivial⟩

theorem a1157 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0028.g1157 ⟨trivial, a1156, trivial⟩

theorem a1158 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0028.g1158 ⟨trivial, a1157, trivial, trivial⟩

theorem a1159 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0028.g1159 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1160 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0029.g1160 ⟨a1159, trivial, trivial, trivial⟩

theorem a1161 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0029.g1161 ⟨trivial, a1160, trivial⟩

theorem a1162 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0029.g1162 ⟨trivial, trivial, trivial⟩

theorem a1163 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0029.g1163 ⟨trivial, a1162, trivial⟩

theorem a1164 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0029.g1164 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1165 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0029.g1165 ⟨trivial, a1164, trivial⟩

theorem a1166 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0029.g1166 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a1165, trivial⟩

theorem a1167 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0029.g1167 ⟨a1166, a1163, a1161, trivial⟩

theorem a1168 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0029.g1168 ⟨trivial, a1167, trivial⟩

theorem a1169 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 3, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0029.g1169 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1170 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0029.g1170 ⟨trivial, a1169, trivial⟩

theorem a1171 : GoodAt (mkPar 11 4) tab11 [1, 0, 6, 3, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0029.g1171 ⟨trivial, trivial, trivial⟩

theorem a1172 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0029.g1172 ⟨trivial, a1171, a1170, trivial⟩

theorem a1173 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 3, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0029.g1173 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1174 : GoodAt (mkPar 11 4) tab11 [6, 6, 3, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0029.g1174 ⟨trivial, a1173, trivial⟩

theorem a1175 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 190 Block0029.g1175 ⟨trivial, a1174, trivial, trivial, trivial, trivial, trivial, a1172, trivial⟩

theorem a1176 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 22 Block0029.g1176 ⟨a1175, a1168, trivial, a1158, trivial, trivial, a1155, trivial⟩

theorem a1177 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0029.g1177 ⟨a1176, a1142, a1126, trivial, trivial⟩

theorem a1178 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0029.g1178 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1179 : GoodAt (mkPar 11 4) tab11 [1, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0029.g1179 ⟨trivial, a1178, trivial⟩

theorem a1180 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0029.g1180 ⟨a1179, a1177, trivial⟩

theorem a1181 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0029.g1181 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1182 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0029.g1182 ⟨a1181, trivial, trivial⟩

theorem a1183 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0029.g1183 ⟨trivial, a1182, trivial⟩

theorem a1184 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0029.g1184 ⟨trivial, trivial, trivial⟩

theorem a1185 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 254 Block0029.g1185 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a1184, trivial⟩

theorem a1186 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0029.g1186 ⟨a1185, a1183, trivial, trivial, trivial⟩

theorem a1187 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 0, 4, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0029.g1187 ⟨trivial, trivial, trivial⟩

theorem a1188 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 0, 4, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0029.g1188 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1189 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 4, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0029.g1189 ⟨a1188, trivial, a1187, trivial⟩

theorem a1190 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 4, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0029.g1190 ⟨trivial, a1189, trivial⟩

theorem a1191 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 4, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0029.g1191 ⟨trivial, trivial, trivial, trivial⟩

theorem a1192 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 0, 0, 4, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0029.g1192 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1193 : GoodAt (mkPar 11 4) tab11 [5, 4, 0, 0, 4, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0029.g1193 ⟨trivial, a1192, trivial⟩

theorem a1194 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 4, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 94 Block0029.g1194 ⟨trivial, a1193, trivial, trivial, trivial, trivial, a1191, trivial⟩

theorem a1195 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 7 Block0029.g1195 ⟨a1194, a1190, trivial, trivial, trivial, trivial⟩

theorem a1196 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0029.g1196 ⟨trivial, a1195, trivial⟩

theorem a1197 : GoodAt (mkPar 11 4) tab11 [4, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0029.g1197 ⟨trivial, a1196, trivial⟩

theorem a1198 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 5, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0029.g1198 ⟨trivial, trivial, trivial, trivial⟩

theorem a1199 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0029.g1199 ⟨trivial, a1198, trivial⟩

theorem a1200 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 0, 5, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0030.g1200 ⟨trivial, trivial, trivial⟩

theorem a1201 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 5, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0030.g1201 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a1200, trivial⟩

theorem a1202 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0030.g1202 ⟨a1201, a1199, trivial⟩

theorem a1203 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0030.g1203 ⟨trivial, a1202, trivial⟩

theorem a1204 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 5, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0030.g1204 ⟨trivial, trivial, trivial⟩

theorem a1205 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 0, 5, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0030.g1205 ⟨trivial, trivial, trivial, trivial⟩

theorem a1206 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 5, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0030.g1206 ⟨trivial, a1205, trivial⟩

theorem a1207 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 190 Block0030.g1207 ⟨trivial, a1206, trivial, trivial, trivial, trivial, trivial, a1204, trivial⟩

theorem a1208 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 7 Block0030.g1208 ⟨a1207, a1203, trivial, trivial, trivial, trivial⟩

theorem a1209 : GoodAt (mkPar 11 4) tab11 [5, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0030.g1209 ⟨trivial, a1208, trivial⟩

theorem a1210 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0030.g1210 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1211 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 4, 6, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0030.g1211 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1212 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 4, 6, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0030.g1212 ⟨trivial, a1211, trivial⟩

theorem a1213 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 6, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 47 Block0030.g1213 ⟨trivial, a1212, trivial, trivial, trivial, trivial, trivial⟩

theorem a1214 : GoodAt (mkPar 11 4) tab11 [0, 4, 6, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0030.g1214 ⟨trivial, a1213, trivial⟩

theorem a1215 : GoodAt (mkPar 11 4) tab11 [4, 6, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0030.g1215 ⟨trivial, a1214, trivial⟩

theorem a1216 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 5, 6, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0030.g1216 ⟨trivial, trivial, trivial, trivial⟩

theorem a1217 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 6, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0030.g1217 ⟨trivial, a1216, trivial⟩

theorem a1218 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 47 Block0030.g1218 ⟨trivial, a1217, trivial, trivial, trivial, trivial, trivial⟩

theorem a1219 : GoodAt (mkPar 11 4) tab11 [5, 6, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0030.g1219 ⟨trivial, a1218, trivial⟩

theorem a1220 : GoodAt (mkPar 11 4) tab11 [6, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 78 Block0030.g1220 ⟨trivial, a1219, a1215, trivial, trivial, trivial, a1210, trivial⟩

theorem a1221 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 14 Block0030.g1221 ⟨a1220, a1209, a1197, trivial, trivial, trivial, a1186, trivial⟩

theorem a1222 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 2 Block0030.g1222 ⟨a1221, a1180, a1122, a1082, trivial, a1081, trivial⟩

theorem a1223 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0030.g1223 ⟨a1222, trivial, trivial⟩

theorem a1224 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0030.g1224 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1225 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0030.g1225 ⟨trivial, a1224, trivial⟩

theorem a1226 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0030.g1226 ⟨trivial, a1225, trivial⟩

theorem a1227 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0030.g1227 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1228 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0030.g1228 ⟨a1227, trivial⟩

theorem a1229 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0030.g1229 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1230 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 7 Block0030.g1230 ⟨a1229, a1228, a1226, trivial, trivial, trivial, trivial⟩

theorem a1231 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0030.g1231 ⟨a1230, trivial, trivial⟩

theorem a1232 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0030.g1232 ⟨trivial, a1231, trivial⟩

theorem a1233 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0030.g1233 ⟨a1232, a1223, trivial⟩

theorem a1234 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0030.g1234 ⟨trivial, trivial, trivial⟩

theorem a1235 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0030.g1235 ⟨trivial, trivial, trivial, trivial⟩

theorem a1236 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0030.g1236 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1237 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 14 Block0030.g1237 ⟨a1236, trivial, trivial, trivial, a1235, trivial⟩

theorem a1238 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0030.g1238 ⟨a1237, a1234, trivial, trivial⟩

theorem a1239 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0030.g1239 ⟨trivial, a1238, trivial⟩

theorem a1240 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0031.g1240 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1241 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0031.g1241 ⟨a1240, a1239, trivial, trivial⟩

theorem a1242 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0031.g1242 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1243 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0031.g1243 ⟨a1242, a1241, trivial⟩

theorem a1244 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0031.g1244 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1245 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0031.g1245 ⟨a1244, trivial⟩

theorem a1246 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0031.g1246 ⟨trivial, trivial, trivial, trivial⟩

theorem a1247 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0031.g1247 ⟨trivial, a1246, a1245, trivial⟩

theorem a1248 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0031.g1248 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1249 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0031.g1249 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1250 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0031.g1250 ⟨trivial, a1249, trivial⟩

theorem a1251 : GoodAt (mkPar 11 4) tab11 [7, 2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0031.g1251 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1252 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 54 Block0031.g1252 ⟨a1251, a1250, trivial, trivial, a1248, trivial, trivial, a1247, trivial⟩

theorem a1253 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0031.g1253 ⟨a1252, trivial, trivial, trivial⟩

theorem a1254 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0031.g1254 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1255 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0031.g1255 ⟨trivial, trivial, a1254, trivial⟩

theorem a1256 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0031.g1256 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1257 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 3, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0031.g1257 ⟨trivial, trivial, trivial⟩

theorem a1258 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 3, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0031.g1258 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1259 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0031.g1259 ⟨a1258, a1257, trivial, trivial, trivial⟩

theorem a1260 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0031.g1260 ⟨trivial, a1259, trivial⟩

theorem a1261 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0031.g1261 ⟨trivial, a1260, trivial, a1256, trivial⟩

theorem a1262 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0031.g1262 ⟨trivial, trivial, trivial, trivial⟩

theorem a1263 : GoodAt (mkPar 11 4) tab11 [2, 3, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0031.g1263 ⟨trivial, a1262, trivial⟩

theorem a1264 : GoodAt (mkPar 11 4) tab11 [3, 3, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0031.g1264 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1265 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0031.g1265 ⟨a1264, a1263, trivial, a1261, trivial⟩

theorem a1266 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0031.g1266 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1267 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0031.g1267 ⟨a1266, trivial, trivial, trivial, trivial⟩

theorem a1268 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0031.g1268 ⟨trivial, trivial, trivial, trivial⟩

theorem a1269 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0031.g1269 ⟨trivial, a1268, trivial⟩

theorem a1270 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 2, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0031.g1270 ⟨trivial, trivial, trivial, trivial⟩

theorem a1271 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0031.g1271 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a1270, trivial⟩

theorem a1272 : GoodAt (mkPar 11 4) tab11 [0, 2, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0031.g1272 ⟨a1271, a1269, trivial, trivial, trivial⟩

theorem a1273 : GoodAt (mkPar 11 4) tab11 [2, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0031.g1273 ⟨trivial, a1272, trivial⟩

theorem a1274 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0031.g1274 ⟨trivial, a1273, trivial, a1267, trivial⟩

theorem a1275 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0031.g1275 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1276 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0031.g1276 ⟨a1275, trivial, trivial, trivial⟩

theorem a1277 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0031.g1277 ⟨trivial, trivial, a1276, trivial⟩

theorem a1278 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0031.g1278 ⟨trivial, trivial, trivial⟩

theorem a1279 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0031.g1279 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
