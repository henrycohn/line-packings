module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_26_gram1330_run : box27686_26_gram1329_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1329_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1329_left

private def box27686_26_gram1330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1329_left 0 0 1 7 (-49249345851547) false).map Grid.toRows)
private def box27686_26_gram1330_left : Option (Grid 12) := box27686_26_gram1330_leftRows.map Grid.ofRows
private theorem box27686_26_gram1330_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1329_left 0 0 1 7 (-49249345851547) false = box27686_26_gram1330_left := by decide +kernel

private def box27686_26_gram1330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1329_left 0 0 1 7 (-49249345851547) true).map Grid.toRows)
private def box27686_26_gram1330_right : Option (Grid 12) := box27686_26_gram1330_rightRows.map Grid.ofRows
private theorem box27686_26_gram1330_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1329_left 0 0 1 7 (-49249345851547) true = box27686_26_gram1330_right := by decide +kernel

private def box27686_26_gram1331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1330_left.bind (run row27686Orientation.signs 11 0x8174817387a18490983084a78173807387a1a4717031))).map Grid.toRows)
private def box27686_26_gram1331_run0 : Option (Grid 12) := box27686_26_gram1331_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1331_run0_eq : (box27686_26_gram1330_left.bind (run row27686Orientation.signs 11 0x8174817387a18490983084a78173807387a1a4717031)) = box27686_26_gram1331_run0 := by decide +kernel

private theorem box27686_26_gram1331_run : box27686_26_gram1330_left.bind (run row27686Orientation.signs 11 0x8174817387a18490983084a78173807387a1a4717031) = box27686_26_gram1331_run0 :=
  box27686_26_gram1331_run0_eq

def box27686_26_gram1331 : Tree 12 := .close 11 0x8174817387a18490983084a78173807387a1a4717031
private theorem box27686_26_gram1331_checked : box27686_26_gram1331.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1330_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1331_run (by decide +kernel)

private def box27686_26_gram1332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1330_right.bind (run row27686Orientation.signs 5 0x9273327087a175a17031))).map Grid.toRows)
private def box27686_26_gram1332_run0 : Option (Grid 12) := box27686_26_gram1332_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1332_run0_eq : (box27686_26_gram1330_right.bind (run row27686Orientation.signs 5 0x9273327087a175a17031)) = box27686_26_gram1332_run0 := by decide +kernel

private theorem box27686_26_gram1332_run : box27686_26_gram1330_right.bind (run row27686Orientation.signs 5 0x9273327087a175a17031) = box27686_26_gram1332_run0 :=
  box27686_26_gram1332_run0_eq

private def box27686_26_gram1332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1332_run0 0 0 3 7 (102649413516536) false).map Grid.toRows)
private def box27686_26_gram1332_left : Option (Grid 12) := box27686_26_gram1332_leftRows.map Grid.ofRows
private theorem box27686_26_gram1332_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1332_run0 0 0 3 7 (102649413516536) false = box27686_26_gram1332_left := by decide +kernel

private def box27686_26_gram1332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1332_run0 0 0 3 7 (102649413516536) true).map Grid.toRows)
private def box27686_26_gram1332_right : Option (Grid 12) := box27686_26_gram1332_rightRows.map Grid.ofRows
private theorem box27686_26_gram1332_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1332_run0 0 0 3 7 (102649413516536) true = box27686_26_gram1332_right := by decide +kernel

private def box27686_26_gram1333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1332_left.bind (run row27686Orientation.signs 20 0x63724081903184909183b0838473817387a1918032709830b3a8b7838173807376536372a3717031))).map Grid.toRows)
private def box27686_26_gram1333_run0 : Option (Grid 12) := box27686_26_gram1333_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1333_run0_eq : (box27686_26_gram1332_left.bind (run row27686Orientation.signs 20 0x63724081903184909183b0838473817387a1918032709830b3a8b7838173807376536372a3717031)) = box27686_26_gram1333_run0 := by decide +kernel

private theorem box27686_26_gram1333_run : box27686_26_gram1332_left.bind (run row27686Orientation.signs 20 0x63724081903184909183b0838473817387a1918032709830b3a8b7838173807376536372a3717031) = box27686_26_gram1333_run0 :=
  box27686_26_gram1333_run0_eq

private def box27686_26_gram1333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1333_run0 0 0 1 10 (39000603088564) false).map Grid.toRows)
private def box27686_26_gram1333_left : Option (Grid 12) := box27686_26_gram1333_leftRows.map Grid.ofRows
private theorem box27686_26_gram1333_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1333_run0 0 0 1 10 (39000603088564) false = box27686_26_gram1333_left := by decide +kernel

private def box27686_26_gram1333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1333_run0 0 0 1 10 (39000603088564) true).map Grid.toRows)
private def box27686_26_gram1333_right : Option (Grid 12) := box27686_26_gram1333_rightRows.map Grid.ofRows
private theorem box27686_26_gram1333_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1333_run0 0 0 1 10 (39000603088564) true = box27686_26_gram1333_right := by decide +kernel

private def box27686_26_gram1334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1333_left.bind (run row27686Orientation.signs 14 0x84906370984060878073765360727081408187a175a184a1a471a451))).map Grid.toRows)
private def box27686_26_gram1334_run0 : Option (Grid 12) := box27686_26_gram1334_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1334_run0_eq : (box27686_26_gram1333_left.bind (run row27686Orientation.signs 14 0x84906370984060878073765360727081408187a175a184a1a471a451)) = box27686_26_gram1334_run0 := by decide +kernel

private theorem box27686_26_gram1334_run : box27686_26_gram1333_left.bind (run row27686Orientation.signs 14 0x84906370984060878073765360727081408187a175a184a1a471a451) = box27686_26_gram1334_run0 :=
  box27686_26_gram1334_run0_eq

private def box27686_26_gram1334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1334_run0 0 0 1 7 (-38465818976938) false).map Grid.toRows)
private def box27686_26_gram1334_left : Option (Grid 12) := box27686_26_gram1334_leftRows.map Grid.ofRows
private theorem box27686_26_gram1334_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1334_run0 0 0 1 7 (-38465818976938) false = box27686_26_gram1334_left := by decide +kernel

private def box27686_26_gram1334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1334_run0 0 0 1 7 (-38465818976938) true).map Grid.toRows)
private def box27686_26_gram1334_right : Option (Grid 12) := box27686_26_gram1334_rightRows.map Grid.ofRows
private theorem box27686_26_gram1334_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1334_run0 0 0 1 7 (-38465818976938) true = box27686_26_gram1334_right := by decide +kernel

private def box27686_26_gram1335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1334_left.bind (run row27686Orientation.signs 4 0x8174817387a18741))).map Grid.toRows)
private def box27686_26_gram1335_run0 : Option (Grid 12) := box27686_26_gram1335_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1335_run0_eq : (box27686_26_gram1334_left.bind (run row27686Orientation.signs 4 0x8174817387a18741)) = box27686_26_gram1335_run0 := by decide +kernel

private theorem box27686_26_gram1335_run : box27686_26_gram1334_left.bind (run row27686Orientation.signs 4 0x8174817387a18741) = box27686_26_gram1335_run0 :=
  box27686_26_gram1335_run0_eq

def box27686_26_gram1335 : Tree 12 := .close 4 0x8174817387a18741
private theorem box27686_26_gram1335_checked : box27686_26_gram1335.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1334_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1335_run (by decide +kernel)

private def box27686_26_gram1336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1334_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b285b2538640b398b58664a5857382735273a653854184906370327098408640608764a581738073a6537653607287a1a4715471a371537175417031))).map Grid.toRows)
private def box27686_26_gram1336_run0 : Option (Grid 12) := box27686_26_gram1336_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1336_run0_eq : (box27686_26_gram1334_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b285b2538640b398b58664a5857382735273a653854184906370327098408640608764a581738073a6537653607287a1a4715471a371537175417031)) = box27686_26_gram1336_run0 := by decide +kernel

private def box27686_26_gram1336_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1336_run0.bind (run row27686Orientation.signs 2 0x31203287))).map Grid.toRows)
private def box27686_26_gram1336_run32 : Option (Grid 12) := box27686_26_gram1336_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1336_run32_eq : (box27686_26_gram1336_run0.bind (run row27686Orientation.signs 2 0x31203287)) = box27686_26_gram1336_run32 := by decide +kernel

private theorem box27686_26_gram1336_run : box27686_26_gram1334_right.bind (run row27686Orientation.signs 34 0x31203287218782b6b285b2538640b398b58664a5857382735273a653854184906370327098408640608764a581738073a6537653607287a1a4715471a371537175417031) = box27686_26_gram1336_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x31203287218782b6b285b2538640b398b58664a5857382735273a653854184906370327098408640608764a581738073a6537653607287a1a4715471a371537175417031 box27686_26_gram1336_run0_eq (box27686_26_gram1336_run32_eq)

def box27686_26_gram1336 : Tree 12 := .close 34 0x31203287218782b6b285b2538640b398b58664a5857382735273a653854184906370327098408640608764a581738073a6537653607287a1a4715471a371537175417031
private theorem box27686_26_gram1336_checked : box27686_26_gram1336.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1334_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1336_run (by decide +kernel)

def box27686_26_gram1334 : Tree 12 := .split 14 0x84906370984060878073765360727081408187a175a184a1a471a451 1 7 (-38465818976938) box27686_26_gram1335 box27686_26_gram1336
private theorem box27686_26_gram1334_checked : box27686_26_gram1334.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1333_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1334_run box27686_26_gram1334_left_eq box27686_26_gram1334_right_eq box27686_26_gram1335_checked box27686_26_gram1336_checked

private def box27686_26_gram1337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1333_right.bind (run row27686Orientation.signs 16 0x84908073708140819831903191838173807387a184a18473817387a1a4714390))).map Grid.toRows)
private def box27686_26_gram1337_run0 : Option (Grid 12) := box27686_26_gram1337_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1337_run0_eq : (box27686_26_gram1333_right.bind (run row27686Orientation.signs 16 0x84908073708140819831903191838173807387a184a18473817387a1a4714390)) = box27686_26_gram1337_run0 := by decide +kernel

private theorem box27686_26_gram1337_run : box27686_26_gram1333_right.bind (run row27686Orientation.signs 16 0x84908073708140819831903191838173807387a184a18473817387a1a4714390) = box27686_26_gram1337_run0 :=
  box27686_26_gram1337_run0_eq

private def box27686_26_gram1337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1337_run0 0 0 1 7 (-38465818976938) false).map Grid.toRows)
private def box27686_26_gram1337_left : Option (Grid 12) := box27686_26_gram1337_leftRows.map Grid.ofRows
private theorem box27686_26_gram1337_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1337_run0 0 0 1 7 (-38465818976938) false = box27686_26_gram1337_left := by decide +kernel

private def box27686_26_gram1337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1337_run0 0 0 1 7 (-38465818976938) true).map Grid.toRows)
private def box27686_26_gram1337_right : Option (Grid 12) := box27686_26_gram1337_rightRows.map Grid.ofRows
private theorem box27686_26_gram1337_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1337_run0 0 0 1 7 (-38465818976938) true = box27686_26_gram1337_right := by decide +kernel

private def box27686_26_gram1338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1337_left.bind (run row27686Orientation.signs 18 0x81748493817387a14391437143a79174817497839183817387a184a19871a471a3719741))).map Grid.toRows)
private def box27686_26_gram1338_run0 : Option (Grid 12) := box27686_26_gram1338_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1338_run0_eq : (box27686_26_gram1337_left.bind (run row27686Orientation.signs 18 0x81748493817387a14391437143a79174817497839183817387a184a19871a471a3719741)) = box27686_26_gram1338_run0 := by decide +kernel

private theorem box27686_26_gram1338_run : box27686_26_gram1337_left.bind (run row27686Orientation.signs 18 0x81748493817387a14391437143a79174817497839183817387a184a19871a471a3719741) = box27686_26_gram1338_run0 :=
  box27686_26_gram1338_run0_eq

def box27686_26_gram1338 : Tree 12 := .close 18 0x81748493817387a14391437143a79174817497839183817387a184a19871a471a3719741
private theorem box27686_26_gram1338_checked : box27686_26_gram1338.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1337_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1338_run (by decide +kernel)

private def box27686_26_gram1339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1337_right.bind (run row27686Orientation.signs 32 0x90316370864096b863a86087b58664a58073a6537653a671983163708640608764a59183857381736173a653765387a185a14081a671a271849063706087817321738073765340818571547153716370327061757653607287a175a184a1a471a3717031))).map Grid.toRows)
private def box27686_26_gram1339_run0 : Option (Grid 12) := box27686_26_gram1339_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1339_run0_eq : (box27686_26_gram1337_right.bind (run row27686Orientation.signs 32 0x90316370864096b863a86087b58664a58073a6537653a671983163708640608764a59183857381736173a653765387a185a14081a671a271849063706087817321738073765340818571547153716370327061757653607287a175a184a1a471a3717031)) = box27686_26_gram1339_run0 := by decide +kernel

private def box27686_26_gram1339_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1339_run0.bind (run row27686Orientation.signs 18 0x90316370864096b863a86087b58664a58073a6537653a671983163708640608764a59183))).map Grid.toRows)
private def box27686_26_gram1339_run32 : Option (Grid 12) := box27686_26_gram1339_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1339_run32_eq : (box27686_26_gram1339_run0.bind (run row27686Orientation.signs 18 0x90316370864096b863a86087b58664a58073a6537653a671983163708640608764a59183)) = box27686_26_gram1339_run32 := by decide +kernel

private theorem box27686_26_gram1339_run : box27686_26_gram1337_right.bind (run row27686Orientation.signs 50 0x90316370864096b863a86087b58664a58073a6537653a671983163708640608764a59183857381736173a653765387a185a14081a671a271849063706087817321738073765340818571547153716370327061757653607287a175a184a1a471a3717031) = box27686_26_gram1339_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x90316370864096b863a86087b58664a58073a6537653a671983163708640608764a59183857381736173a653765387a185a14081a671a271849063706087817321738073765340818571547153716370327061757653607287a175a184a1a471a3717031 box27686_26_gram1339_run0_eq (box27686_26_gram1339_run32_eq)

private def box27686_26_gram1339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1339_run32 0 0 3 7 (96753532718449) false).map Grid.toRows)
private def box27686_26_gram1339_left : Option (Grid 12) := box27686_26_gram1339_leftRows.map Grid.ofRows
private theorem box27686_26_gram1339_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1339_run32 0 0 3 7 (96753532718449) false = box27686_26_gram1339_left := by decide +kernel

private def box27686_26_gram1339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1339_run32 0 0 3 7 (96753532718449) true).map Grid.toRows)
private def box27686_26_gram1339_right : Option (Grid 12) := box27686_26_gram1339_rightRows.map Grid.ofRows
private theorem box27686_26_gram1339_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1339_run32 0 0 3 7 (96753532718449) true = box27686_26_gram1339_right := by decide +kernel

private def box27686_26_gram1340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1339_left.bind (run row27686Orientation.signs 32 0x108381a28072703287a1a281a2713271213032103287218782b6b2858640608782b6b58664a55273817321738073a653b253763287a1408184906490637032708640b3a86087b58664a585738273527381738073a65360727632a371537170313270))).map Grid.toRows)
private def box27686_26_gram1340_run0 : Option (Grid 12) := box27686_26_gram1340_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1340_run0_eq : (box27686_26_gram1339_left.bind (run row27686Orientation.signs 32 0x108381a28072703287a1a281a2713271213032103287218782b6b2858640608782b6b58664a55273817321738073a653b253763287a1408184906490637032708640b3a86087b58664a585738273527381738073a65360727632a371537170313270)) = box27686_26_gram1340_run0 := by decide +kernel

private def box27686_26_gram1340_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1340_run0.bind (run row27686Orientation.signs 17 0x108381a28072703287a1a281a2713271213032103287218782b6b2858640608782b6))).map Grid.toRows)
private def box27686_26_gram1340_run32 : Option (Grid 12) := box27686_26_gram1340_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1340_run32_eq : (box27686_26_gram1340_run0.bind (run row27686Orientation.signs 17 0x108381a28072703287a1a281a2713271213032103287218782b6b2858640608782b6)) = box27686_26_gram1340_run32 := by decide +kernel

private theorem box27686_26_gram1340_run : box27686_26_gram1339_left.bind (run row27686Orientation.signs 49 0x108381a28072703287a1a281a2713271213032103287218782b6b2858640608782b6b58664a55273817321738073a653b253763287a1408184906490637032708640b3a86087b58664a585738273527381738073a65360727632a371537170313270) = box27686_26_gram1340_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x108381a28072703287a1a281a2713271213032103287218782b6b2858640608782b6b58664a55273817321738073a653b253763287a1408184906490637032708640b3a86087b58664a585738273527381738073a65360727632a371537170313270 box27686_26_gram1340_run0_eq (box27686_26_gram1340_run32_eq)

def box27686_26_gram1340 : Tree 12 := .close 49 0x108381a28072703287a1a281a2713271213032103287218782b6b2858640608782b6b58664a55273817321738073a653b253763287a1408184906490637032708640b3a86087b58664a585738273527381738073a65360727632a371537170313270
private theorem box27686_26_gram1340_checked : box27686_26_gram1340.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1339_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1340_run (by decide +kernel)

private def box27686_26_gram1341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1339_right.bind (run row27686Orientation.signs 32 0x80b990b8b062b281b180b098b297b197608782b6978391838273817321738073b2539253763287a1b7819541983192a0b180637032708640b3a9b3a863a8b098b1976087b58664a5b785a98397839183857352738173a0738073a65376536072a3715371703163703270))).map Grid.toRows)
private def box27686_26_gram1341_run0 : Option (Grid 12) := box27686_26_gram1341_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1341_run0_eq : (box27686_26_gram1339_right.bind (run row27686Orientation.signs 32 0x80b990b8b062b281b180b098b297b197608782b6978391838273817321738073b2539253763287a1b7819541983192a0b180637032708640b3a9b3a863a8b098b1976087b58664a5b785a98397839183857352738173a0738073a65376536072a3715371703163703270)) = box27686_26_gram1341_run0 := by decide +kernel

private def box27686_26_gram1341_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1341_run0.bind (run row27686Orientation.signs 21 0x80b990b8b062b281b180b098b297b197608782b6978391838273817321738073b2539253763287a1b781))).map Grid.toRows)
private def box27686_26_gram1341_run32 : Option (Grid 12) := box27686_26_gram1341_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1341_run32_eq : (box27686_26_gram1341_run0.bind (run row27686Orientation.signs 21 0x80b990b8b062b281b180b098b297b197608782b6978391838273817321738073b2539253763287a1b781)) = box27686_26_gram1341_run32 := by decide +kernel

private theorem box27686_26_gram1341_run : box27686_26_gram1339_right.bind (run row27686Orientation.signs 53 0x80b990b8b062b281b180b098b297b197608782b6978391838273817321738073b2539253763287a1b7819541983192a0b180637032708640b3a9b3a863a8b098b1976087b58664a5b785a98397839183857352738173a0738073a65376536072a3715371703163703270) = box27686_26_gram1341_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x80b990b8b062b281b180b098b297b197608782b6978391838273817321738073b2539253763287a1b7819541983192a0b180637032708640b3a9b3a863a8b098b1976087b58664a5b785a98397839183857352738173a0738073a65376536072a3715371703163703270 box27686_26_gram1341_run0_eq (box27686_26_gram1341_run32_eq)

def box27686_26_gram1341 : Tree 12 := .close 53 0x80b990b8b062b281b180b098b297b197608782b6978391838273817321738073b2539253763287a1b7819541983192a0b180637032708640b3a9b3a863a8b098b1976087b58664a5b785a98397839183857352738173a0738073a65376536072a3715371703163703270
private theorem box27686_26_gram1341_checked : box27686_26_gram1341.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1339_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1341_run (by decide +kernel)

def box27686_26_gram1339 : Tree 12 := .split 50 0x90316370864096b863a86087b58664a58073a6537653a671983163708640608764a59183857381736173a653765387a185a14081a671a271849063706087817321738073765340818571547153716370327061757653607287a175a184a1a471a3717031 3 7 (96753532718449) box27686_26_gram1340 box27686_26_gram1341
private theorem box27686_26_gram1339_checked : box27686_26_gram1339.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1337_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1339_run box27686_26_gram1339_left_eq box27686_26_gram1339_right_eq box27686_26_gram1340_checked box27686_26_gram1341_checked

def box27686_26_gram1337 : Tree 12 := .split 16 0x84908073708140819831903191838173807387a184a18473817387a1a4714390 1 7 (-38465818976938) box27686_26_gram1338 box27686_26_gram1339
private theorem box27686_26_gram1337_checked : box27686_26_gram1337.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1333_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1337_run box27686_26_gram1337_left_eq box27686_26_gram1337_right_eq box27686_26_gram1338_checked box27686_26_gram1339_checked

def box27686_26_gram1333 : Tree 12 := .split 20 0x63724081903184909183b0838473817387a1918032709830b3a8b7838173807376536372a3717031 1 10 (39000603088564) box27686_26_gram1334 box27686_26_gram1337
private theorem box27686_26_gram1333_checked : box27686_26_gram1333.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1332_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1333_run box27686_26_gram1333_left_eq box27686_26_gram1333_right_eq box27686_26_gram1334_checked box27686_26_gram1337_checked

private def box27686_26_gram1342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1332_right.bind (run row27686Orientation.signs 19 0x8173217387a1b781b193b183b3989831a287b783918382738173a07380739143987143719731))).map Grid.toRows)
private def box27686_26_gram1342_run0 : Option (Grid 12) := box27686_26_gram1342_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1342_run0_eq : (box27686_26_gram1332_right.bind (run row27686Orientation.signs 19 0x8173217387a1b781b193b183b3989831a287b783918382738173a07380739143987143719731)) = box27686_26_gram1342_run0 := by decide +kernel

private theorem box27686_26_gram1342_run : box27686_26_gram1332_right.bind (run row27686Orientation.signs 19 0x8173217387a1b781b193b183b3989831a287b783918382738173a07380739143987143719731) = box27686_26_gram1342_run0 :=
  box27686_26_gram1342_run0_eq

private def box27686_26_gram1342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1342_run0 0 0 1 10 (39000603088564) false).map Grid.toRows)
private def box27686_26_gram1342_left : Option (Grid 12) := box27686_26_gram1342_leftRows.map Grid.ofRows
private theorem box27686_26_gram1342_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1342_run0 0 0 1 10 (39000603088564) false = box27686_26_gram1342_left := by decide +kernel

private def box27686_26_gram1342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1342_run0 0 0 1 10 (39000603088564) true).map Grid.toRows)
private def box27686_26_gram1342_right : Option (Grid 12) := box27686_26_gram1342_rightRows.map Grid.ofRows
private theorem box27686_26_gram1342_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1342_run0 0 0 1 10 (39000603088564) true = box27686_26_gram1342_right := by decide +kernel

private def box27686_26_gram1343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1342_left.bind (run row27686Orientation.signs 30 0x90b8b072b2a1ba81b7817081a2718031b198b197978391838173217387a1b781983197313250b19797839183718352738173504387a175a150a1a081))).map Grid.toRows)
private def box27686_26_gram1343_run0 : Option (Grid 12) := box27686_26_gram1343_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1343_run0_eq : (box27686_26_gram1342_left.bind (run row27686Orientation.signs 30 0x90b8b072b2a1ba81b7817081a2718031b198b197978391838173217387a1b781983197313250b19797839183718352738173504387a175a150a1a081)) = box27686_26_gram1343_run0 := by decide +kernel

private theorem box27686_26_gram1343_run : box27686_26_gram1342_left.bind (run row27686Orientation.signs 30 0x90b8b072b2a1ba81b7817081a2718031b198b197978391838173217387a1b781983197313250b19797839183718352738173504387a175a150a1a081) = box27686_26_gram1343_run0 :=
  box27686_26_gram1343_run0_eq

def box27686_26_gram1343 : Tree 12 := .close 30 0x90b8b072b2a1ba81b7817081a2718031b198b197978391838173217387a1b781983197313250b19797839183718352738173504387a175a150a1a081
private theorem box27686_26_gram1343_checked : box27686_26_gram1343.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1342_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1343_run (by decide +kernel)

private def box27686_26_gram1344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1342_right.bind (run row27686Orientation.signs 21 0x21a0b197b183b7818490a980b398b197b183b781a081983190318031b398b19797839183817387a19831))).map Grid.toRows)
private def box27686_26_gram1344_run0 : Option (Grid 12) := box27686_26_gram1344_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1344_run0_eq : (box27686_26_gram1342_right.bind (run row27686Orientation.signs 21 0x21a0b197b183b7818490a980b398b197b183b781a081983190318031b398b19797839183817387a19831)) = box27686_26_gram1344_run0 := by decide +kernel

private theorem box27686_26_gram1344_run : box27686_26_gram1342_right.bind (run row27686Orientation.signs 21 0x21a0b197b183b7818490a980b398b197b183b781a081983190318031b398b19797839183817387a19831) = box27686_26_gram1344_run0 :=
  box27686_26_gram1344_run0_eq

private def box27686_26_gram1344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1344_run0 0 0 1 7 (-38465818976938) false).map Grid.toRows)
private def box27686_26_gram1344_left : Option (Grid 12) := box27686_26_gram1344_leftRows.map Grid.ofRows
private theorem box27686_26_gram1344_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1344_run0 0 0 1 7 (-38465818976938) false = box27686_26_gram1344_left := by decide +kernel

private def box27686_26_gram1344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1344_run0 0 0 1 7 (-38465818976938) true).map Grid.toRows)
private def box27686_26_gram1344_right : Option (Grid 12) := box27686_26_gram1344_rightRows.map Grid.ofRows
private theorem box27686_26_gram1344_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1344_run0 0 0 1 7 (-38465818976938) true = box27686_26_gram1344_right := by decide +kernel

private def box27686_26_gram1345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1344_left.bind (run row27686Orientation.signs 5 0x8174817387a184a1a471))).map Grid.toRows)
private def box27686_26_gram1345_run0 : Option (Grid 12) := box27686_26_gram1345_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1345_run0_eq : (box27686_26_gram1344_left.bind (run row27686Orientation.signs 5 0x8174817387a184a1a471)) = box27686_26_gram1345_run0 := by decide +kernel

private theorem box27686_26_gram1345_run : box27686_26_gram1344_left.bind (run row27686Orientation.signs 5 0x8174817387a184a1a471) = box27686_26_gram1345_run0 :=
  box27686_26_gram1345_run0_eq

def box27686_26_gram1345 : Tree 12 := .close 5 0x8174817387a184a1a471
private theorem box27686_26_gram1345_checked : box27686_26_gram1345.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1344_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1345_run (by decide +kernel)

private def box27686_26_gram1346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1344_right.bind (run row27686Orientation.signs 20 0x80b990b88073b072b2a1ba81b7817081a27121a0b1a9a98387a1ba81ba71a971a371a27197317031))).map Grid.toRows)
private def box27686_26_gram1346_run0 : Option (Grid 12) := box27686_26_gram1346_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1346_run0_eq : (box27686_26_gram1344_right.bind (run row27686Orientation.signs 20 0x80b990b88073b072b2a1ba81b7817081a27121a0b1a9a98387a1ba81ba71a971a371a27197317031)) = box27686_26_gram1346_run0 := by decide +kernel

private theorem box27686_26_gram1346_run : box27686_26_gram1344_right.bind (run row27686Orientation.signs 20 0x80b990b88073b072b2a1ba81b7817081a27121a0b1a9a98387a1ba81ba71a971a371a27197317031) = box27686_26_gram1346_run0 :=
  box27686_26_gram1346_run0_eq

def box27686_26_gram1346 : Tree 12 := .close 20 0x80b990b88073b072b2a1ba81b7817081a27121a0b1a9a98387a1ba81ba71a971a371a27197317031
private theorem box27686_26_gram1346_checked : box27686_26_gram1346.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1344_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1346_run (by decide +kernel)

def box27686_26_gram1344 : Tree 12 := .split 21 0x21a0b197b183b7818490a980b398b197b183b781a081983190318031b398b19797839183817387a19831 1 7 (-38465818976938) box27686_26_gram1345 box27686_26_gram1346
private theorem box27686_26_gram1344_checked : box27686_26_gram1344.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1342_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1344_run box27686_26_gram1344_left_eq box27686_26_gram1344_right_eq box27686_26_gram1345_checked box27686_26_gram1346_checked

def box27686_26_gram1342 : Tree 12 := .split 19 0x8173217387a1b781b193b183b3989831a287b783918382738173a07380739143987143719731 1 10 (39000603088564) box27686_26_gram1343 box27686_26_gram1344
private theorem box27686_26_gram1342_checked : box27686_26_gram1342.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1332_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1342_run box27686_26_gram1342_left_eq box27686_26_gram1342_right_eq box27686_26_gram1343_checked box27686_26_gram1344_checked

def box27686_26_gram1332 : Tree 12 := .split 5 0x9273327087a175a17031 3 7 (102649413516536) box27686_26_gram1333 box27686_26_gram1342
private theorem box27686_26_gram1332_checked : box27686_26_gram1332.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1330_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1332_run box27686_26_gram1332_left_eq box27686_26_gram1332_right_eq box27686_26_gram1333_checked box27686_26_gram1342_checked

def box27686_26_gram1330 : Tree 12 := .split 0 0x0 1 7 (-49249345851547) box27686_26_gram1331 box27686_26_gram1332
theorem box27686_26_gram1330_checked : box27686_26_gram1330.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1329_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1330_run box27686_26_gram1330_left_eq box27686_26_gram1330_right_eq box27686_26_gram1331_checked box27686_26_gram1332_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
