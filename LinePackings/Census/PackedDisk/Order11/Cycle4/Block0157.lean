module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0157

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6280 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 1, 0, 1, 0, 0, 0, 3, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6281 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 0, 1, 0, 0, 0, 3, 1, 1, 0] 5 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6282 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 0, 0, 0, 3, 1, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6283 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 0, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6284 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 0, 0, 0, 3, 1, 1, 0] 4 15 w = true :=
  ⟨unpackHints 4 16 72 [
      (5, 0x7100c3091454a0134c9900c30914541c0cefa4dcb3322349001fb20090f51010332400d0900945204c33a10cef)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6285 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 0, 3, 1, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6286 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6287 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 2, 0, 0, 1, 1, 0, 0, 0, 3, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6288 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 0, 1, 1, 0, 0, 0, 3, 1, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6289 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 1, 1, 0, 0, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6290 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 1, 1, 0, 0, 0, 3, 1, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6291 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 1, 0, 0, 0, 3, 1, 1, 0] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6292 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 0, 0, 0, 3, 1, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6293 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6294 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6295 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 0, 0, 0, 3, 1, 1, 0] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6296 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 0, 3, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6297 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 1, 1, 0, 0, 0, 3, 1, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6298 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 1, 0, 0, 0, 3, 1, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6299 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 1, 0, 0, 0, 3, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6300 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 1, 0, 0, 0, 3, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6301 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 1, 0, 0, 0, 3, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6302 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 2, 1, 1, 0, 0, 0, 3, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6303 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 2, 1, 1, 0, 0, 0, 3, 1, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6304 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 1, 1, 0, 0, 0, 3, 1, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6305 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 1, 1, 0, 0, 0, 3, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6306 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 1, 0, 0, 0, 3, 1, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6307 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 0, 3, 1, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6308 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 0, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] 4 15 w = true :=
  ⟨unpackHints 4 16 72 [
      (7, 0x93ab03b54022461f47000828291369df0058008c4931557a630ab820142930d472620e66ac9d03b54022461f460104a719958a671202000407209051da9116)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6309 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] 3 3 w = true :=
  ⟨unpackHints 4 16 72 [
      (1, 0xb331e34900910c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6310 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6311 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6312 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 3, 1, 0, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] 4 15 w = true :=
  ⟨unpackHints 4 16 72 [
      (44, 0x851b23bd4022461fdc851b23bd4022461fdeac9b03bd4022461fc2851b23bd4022461fddac9b03bd4022461fc1ac9b03bd4022461fc0855b23bd4022461fcf855b23bd4022461fd09d5b03bd4022461fb8855b23bd4022461fd17d1b23c540224620d92014c408d37561126c7d5b23c540224620d37d5b23c540224620d4955b03bd4022461fc3955b03bd4022461fc4049b03bd4022460194855b23bd4022461fd2855b23bd4022461fd39d5b03bd4022461fb9acdb03bd4022461fb7041b23bd402246019704db03bd4022460192a3db23c540224620da2018a3090f956015cfa3db23c540224620db93db43c540224620e393db43c540224620e493db43c540224620e5abdb23c540224620d6abdb23c540224620d7abdb23c540224620d2abdb23c540224620d503db23c540224601b90104c42a9389de14c520142930d472620e75ac9b03bd4022461fc5011829291579e312fdac1b23bd4022461fd4001b03bd402246912d001b03bd402246912f001b03bd402246912e0104a332919a5d14c4001b03bd402246912c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6313 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 1, 0, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6314 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 1, 0, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6315 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] 5 30 w = true :=
  ⟨unpackHints 4 16 72 [
      (31, 0x11429411569df0c8ea4dcb3322349001fe00184c4114f95600b3c0100a3090d84dc00a6a41b23bd4022461ff0a41b23bd4022461fefa41b23bd4022461ff2a41b23bd4022461ff10288c408d3756111cfac1b23bd4022461fe9ac1b23bd4022461febac1b23bd4022461fea0184c41151a3e411ce118102224dabd51ac2ac1b23bd4022461fec7c9b43c540224620e7a41b23bd4022461ff301142930d472620e33a41b23bd4022461ff4a41b23bd4022461ff5008c4731558a671098941b43bd4022461ff7ac1b23bd4022461fedac1b23bd4022461fe8041b23bd402246019b041b23bd402246019c008c4731558a671ad09d1cb3322349001fe12014c408d3756112040104642991a3e41204000483008f54599122)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6316 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6317 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6318 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6319 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 2, 1, 0, 0, 0, 3, 1, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0157
