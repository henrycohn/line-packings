module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0032
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0033
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0034
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0035
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0007

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a1280 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0032.g1280 ⟨a1279, a1278, a1277, trivial⟩

theorem a1281 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0032.g1281 ⟨trivial, a1280, trivial⟩

theorem a1282 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0032.g1282 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1283 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0032.g1283 ⟨trivial, trivial, a1282, trivial⟩

theorem a1284 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0032.g1284 ⟨trivial, trivial, trivial, trivial⟩

theorem a1285 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0032.g1285 ⟨trivial, a1284, a1283, trivial⟩

theorem a1286 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0032.g1286 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1287 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0032.g1287 ⟨trivial, a1286, trivial⟩

theorem a1288 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0032.g1288 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1289 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 62 Block0032.g1289 ⟨a1288, a1287, trivial, trivial, trivial, trivial, trivial, a1285, trivial⟩

theorem a1290 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0032.g1290 ⟨a1289, a1281, trivial, trivial, trivial⟩

theorem a1291 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0032.g1291 ⟨trivial, a1290, trivial⟩

theorem a1292 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0032.g1292 ⟨trivial, trivial, trivial, trivial⟩

theorem a1293 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0032.g1293 ⟨trivial, a1292, trivial⟩

theorem a1294 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0032.g1294 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1295 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0032.g1295 ⟨a1294, a1293, trivial, trivial, trivial⟩

theorem a1296 : GoodAt (mkPar 11 4) tab11 [0, 4, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0032.g1296 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1297 : GoodAt (mkPar 11 4) tab11 [4, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0032.g1297 ⟨trivial, trivial, trivial, a1296, trivial⟩

theorem a1298 : GoodAt (mkPar 11 4) tab11 [0, 2, 5, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0032.g1298 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1299 : GoodAt (mkPar 11 4) tab11 [2, 5, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0032.g1299 ⟨trivial, a1298, trivial⟩

theorem a1300 : GoodAt (mkPar 11 4) tab11 [5, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 11 Block0032.g1300 ⟨trivial, a1299, trivial, trivial, trivial⟩

theorem a1301 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 7, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0032.g1301 ⟨trivial, trivial, trivial, trivial⟩

theorem a1302 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 7, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0032.g1302 ⟨trivial, trivial, a1301, trivial⟩

theorem a1303 : GoodAt (mkPar 11 4) tab11 [3, 0, 7, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0032.g1303 ⟨trivial, a1302, trivial⟩

theorem a1304 : GoodAt (mkPar 11 4) tab11 [4, 0, 7, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0032.g1304 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1305 : GoodAt (mkPar 11 4) tab11 [0, 7, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 7 Block0032.g1305 ⟨a1304, a1303, trivial, trivial, trivial, trivial⟩

theorem a1306 : GoodAt (mkPar 11 4) tab11 [7, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0032.g1306 ⟨trivial, a1305, trivial⟩

theorem a1307 : GoodAt (mkPar 11 4) tab11 [8, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0032.g1307 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1308 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 78 Block0032.g1308 ⟨a1307, a1306, trivial, a1300, a1297, trivial, trivial, trivial, a1295, trivial⟩

theorem a1309 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 2 Block0032.g1309 ⟨a1308, a1291, a1274, a1265, a1255, trivial, a1253, trivial⟩

theorem a1310 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0032.g1310 ⟨a1309, a1243, trivial, trivial⟩

theorem a1311 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0032.g1311 ⟨trivial, trivial, trivial, trivial⟩

theorem a1312 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0032.g1312 ⟨trivial, a1311, trivial⟩

theorem a1313 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0032.g1313 ⟨a1312, trivial⟩

theorem a1314 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 2, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0032.g1314 ⟨trivial, trivial, trivial, trivial⟩

theorem a1315 : GoodAt (mkPar 11 4) tab11 [1, 1, 2, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0032.g1315 ⟨trivial, a1314, trivial⟩

theorem a1316 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0032.g1316 ⟨trivial, a1315, trivial, trivial⟩

theorem a1317 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0032.g1317 ⟨a1316, a1313, trivial⟩

theorem a1318 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0032.g1318 ⟨trivial, trivial, trivial, trivial⟩

theorem a1319 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0032.g1319 ⟨a1318, trivial, trivial⟩

theorem a1320 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0033.g1320 ⟨trivial, a1319, trivial⟩

theorem a1321 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0033.g1321 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1322 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0033.g1322 ⟨a1321, trivial, trivial⟩

theorem a1323 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0033.g1323 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1324 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0033.g1324 ⟨a1323, trivial, trivial⟩

theorem a1325 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0033.g1325 ⟨trivial, a1324, trivial⟩

theorem a1326 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0033.g1326 ⟨trivial, a1325, trivial⟩

theorem a1327 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0033.g1327 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1328 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0033.g1328 ⟨a1327, trivial, trivial⟩

theorem a1329 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0033.g1329 ⟨trivial, a1328, trivial⟩

theorem a1330 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 8 Block0033.g1330 ⟨trivial, a1329, a1326, a1322, trivial⟩

theorem a1331 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0033.g1331 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1332 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0033.g1332 ⟨trivial, a1331, trivial⟩

theorem a1333 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0033.g1333 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1334 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0033.g1334 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a1333, trivial⟩

theorem a1335 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0033.g1335 ⟨a1334, a1332, trivial, trivial⟩

theorem a1336 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0033.g1336 ⟨trivial, a1335, trivial⟩

theorem a1337 : GoodAt (mkPar 11 4) tab11 [4, 0, 1, 0, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0033.g1337 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1338 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 15 Block0033.g1338 ⟨a1337, trivial, trivial, trivial, trivial, trivial⟩

theorem a1339 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 1, 0, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0033.g1339 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1340 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0033.g1340 ⟨trivial, a1339, trivial⟩

theorem a1341 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0033.g1341 ⟨trivial, a1340, trivial⟩

theorem a1342 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0033.g1342 ⟨trivial, a1341, trivial⟩

theorem a1343 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 1, 0, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0033.g1343 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1344 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0033.g1344 ⟨trivial, a1343, trivial⟩

theorem a1345 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0033.g1345 ⟨trivial, a1344, trivial⟩

theorem a1346 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0033.g1346 ⟨trivial, trivial, trivial, trivial, trivial, a1345, trivial⟩

theorem a1347 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0033.g1347 ⟨a1346, a1342, a1338, trivial⟩

theorem a1348 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0033.g1348 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1349 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 2, 0, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0033.g1349 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1350 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 0, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0033.g1350 ⟨trivial, a1349, trivial⟩

theorem a1351 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 22 Block0033.g1351 ⟨trivial, a1350, trivial, trivial, a1348, trivial⟩

theorem a1352 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0033.g1352 ⟨trivial, a1351, trivial⟩

theorem a1353 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0033.g1353 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1354 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0033.g1354 ⟨trivial, trivial, a1353, trivial⟩

theorem a1355 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0033.g1355 ⟨trivial, a1354, trivial⟩

theorem a1356 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0033.g1356 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1357 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 14 Block0033.g1357 ⟨a1356, a1355, trivial, trivial, trivial, a1352, trivial⟩

theorem a1358 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0033.g1358 ⟨a1357, a1347, a1336, trivial⟩

theorem a1359 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0033.g1359 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1360 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0034.g1360 ⟨trivial, a1359, trivial⟩

theorem a1361 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0034.g1361 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1362 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0034.g1362 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1363 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0034.g1363 ⟨trivial, a1362, trivial⟩

theorem a1364 : GoodAt (mkPar 11 4) tab11 [1, 3, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0034.g1364 ⟨trivial, a1363, trivial⟩

theorem a1365 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0034.g1365 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1366 : GoodAt (mkPar 11 4) tab11 [2, 3, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0034.g1366 ⟨trivial, a1365, trivial⟩

theorem a1367 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 8 Block0034.g1367 ⟨trivial, a1366, a1364, a1361, trivial⟩

theorem a1368 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0034.g1368 ⟨trivial, trivial, trivial, trivial⟩

theorem a1369 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0034.g1369 ⟨trivial, a1368, trivial⟩

theorem a1370 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0034.g1370 ⟨trivial, a1369, trivial⟩

theorem a1371 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0034.g1371 ⟨trivial, trivial, trivial, trivial⟩

theorem a1372 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0034.g1372 ⟨trivial, a1371, trivial⟩

theorem a1373 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0034.g1373 ⟨trivial, trivial, trivial, trivial⟩

theorem a1374 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0034.g1374 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1375 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0034.g1375 ⟨trivial, a1374, trivial⟩

theorem a1376 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0034.g1376 ⟨trivial, trivial, trivial, trivial, trivial, a1375, trivial⟩

theorem a1377 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0034.g1377 ⟨a1376, a1373, a1372, trivial⟩

theorem a1378 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0034.g1378 ⟨trivial, a1377, trivial⟩

theorem a1379 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0034.g1379 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1380 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0034.g1380 ⟨trivial, a1379, trivial⟩

theorem a1381 : GoodAt (mkPar 11 4) tab11 [1, 0, 6, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0034.g1381 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1382 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 6, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0034.g1382 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1383 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0034.g1383 ⟨trivial, a1382, trivial⟩

theorem a1384 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0034.g1384 ⟨trivial, a1383, trivial⟩

theorem a1385 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0034.g1385 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1386 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 0 Block0034.g1386 ⟨a1385, a1384, a1381, a1380, trivial⟩

theorem a1387 : GoodAt (mkPar 11 4) tab11 [4, 6, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0034.g1387 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1388 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0034.g1388 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1389 : GoodAt (mkPar 11 4) tab11 [6, 6, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0034.g1389 ⟨trivial, a1388, trivial⟩

theorem a1390 : GoodAt (mkPar 11 4) tab11 [0, 7, 6, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0034.g1390 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1391 : GoodAt (mkPar 11 4) tab11 [7, 6, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0034.g1391 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a1390, trivial⟩

theorem a1392 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 46 Block0034.g1392 ⟨a1391, a1389, trivial, a1387, trivial, trivial, trivial, a1386, trivial⟩

theorem a1393 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 2 Block0034.g1393 ⟨a1392, a1378, a1370, a1367, a1360, trivial, a1358, trivial⟩

theorem a1394 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0034.g1394 ⟨a1393, a1330, trivial, trivial⟩

theorem a1395 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0034.g1395 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1396 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0034.g1396 ⟨a1395, trivial, trivial, trivial⟩

theorem a1397 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0034.g1397 ⟨trivial, a1396, trivial⟩

theorem a1398 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0034.g1398 ⟨a1397, a1394, trivial⟩

theorem a1399 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0034.g1399 ⟨trivial, trivial, trivial, trivial⟩

theorem a1400 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0035.g1400 ⟨trivial, a1399, trivial, trivial⟩

theorem a1401 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0035.g1401 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1402 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0035.g1402 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1403 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0035.g1403 ⟨trivial, a1402, trivial⟩

theorem a1404 : GoodAt (mkPar 11 4) tab11 [7, 2, 0, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0035.g1404 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1405 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 54 Block0035.g1405 ⟨a1404, a1403, trivial, trivial, a1401, trivial, trivial, a1400, trivial⟩

theorem a1406 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0035.g1406 ⟨a1405, trivial, trivial, trivial⟩

theorem a1407 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0035.g1407 ⟨trivial, trivial, trivial, trivial⟩

theorem a1408 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0035.g1408 ⟨trivial, a1407, trivial⟩

theorem a1409 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0035.g1409 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1410 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0035.g1410 ⟨trivial, trivial, a1409, trivial⟩

theorem a1411 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 3, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0035.g1411 ⟨trivial, trivial, trivial, trivial⟩

theorem a1412 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 3, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0035.g1412 ⟨trivial, a1411, trivial⟩

theorem a1413 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 3, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0035.g1413 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1414 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0035.g1414 ⟨a1413, a1412, trivial, trivial, trivial⟩

theorem a1415 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0035.g1415 ⟨trivial, a1414, trivial⟩

theorem a1416 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0035.g1416 ⟨trivial, a1415, a1410, trivial⟩

theorem a1417 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0035.g1417 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1418 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0035.g1418 ⟨trivial, trivial, a1417, trivial⟩

theorem a1419 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0035.g1419 ⟨trivial, trivial, trivial⟩

theorem a1420 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 5, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0035.g1420 ⟨trivial, trivial, trivial⟩

theorem a1421 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 0, 5, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0035.g1421 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1422 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 5, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0035.g1422 ⟨trivial, a1421, trivial⟩

theorem a1423 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 5, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0035.g1423 ⟨trivial, trivial, trivial, trivial, trivial, a1422, trivial⟩

theorem a1424 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0035.g1424 ⟨a1423, a1420, a1419, trivial⟩

theorem a1425 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0035.g1425 ⟨trivial, a1424, trivial⟩

theorem a1426 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 5, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0035.g1426 ⟨trivial, trivial, trivial, trivial⟩

theorem a1427 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0035.g1427 ⟨trivial, a1426, trivial, trivial⟩

theorem a1428 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 5, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0035.g1428 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1429 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 5, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0035.g1429 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1430 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 5, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0035.g1430 ⟨trivial, a1429, trivial⟩

theorem a1431 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 5, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0035.g1431 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1432 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 54 Block0035.g1432 ⟨a1431, a1430, trivial, trivial, a1428, trivial, trivial, a1427, trivial⟩

theorem a1433 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0035.g1433 ⟨a1432, a1425, trivial, trivial, trivial⟩

theorem a1434 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0035.g1434 ⟨trivial, a1433, trivial⟩

theorem a1435 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0035.g1435 ⟨trivial, trivial, trivial, trivial⟩

theorem a1436 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0035.g1436 ⟨trivial, a1435, trivial⟩

theorem a1437 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0035.g1437 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1438 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0035.g1438 ⟨a1437, a1436, trivial, trivial, trivial⟩

theorem a1439 : GoodAt (mkPar 11 4) tab11 [4, 6, 3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0035.g1439 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
