module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_20_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram896_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_20_gram897_run0 : Option (Grid 12) := box27686_20_gram897_run0Rows.map Grid.ofRows
private theorem box27686_20_gram897_run0_eq : (box27686_20_gram896_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_20_gram897_run0 := by decide +kernel

private theorem box27686_20_gram897_run : box27686_20_gram896_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_20_gram897_run0 :=
  box27686_20_gram897_run0_eq

private def box27686_20_gram897_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram897_run0 0 0 3 7 (76987106416912) false).map Grid.toRows)
private def box27686_20_gram897_left : Option (Grid 12) := box27686_20_gram897_leftRows.map Grid.ofRows
private theorem box27686_20_gram897_left_eq : splitChild? row27686Orientation.signs box27686_20_gram897_run0 0 0 3 7 (76987106416912) false = box27686_20_gram897_left := by decide +kernel

private def box27686_20_gram897_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram897_run0 0 0 3 7 (76987106416912) true).map Grid.toRows)
private def box27686_20_gram897_right : Option (Grid 12) := box27686_20_gram897_rightRows.map Grid.ofRows
private theorem box27686_20_gram897_right_eq : splitChild? row27686Orientation.signs box27686_20_gram897_run0 0 0 3 7 (76987106416912) true = box27686_20_gram897_right := by decide +kernel

private def box27686_20_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram897_left.bind (run row27686Orientation.signs 8 0x9783983080737653637287a132707031))).map Grid.toRows)
private def box27686_20_gram898_run0 : Option (Grid 12) := box27686_20_gram898_run0Rows.map Grid.ofRows
private theorem box27686_20_gram898_run0_eq : (box27686_20_gram897_left.bind (run row27686Orientation.signs 8 0x9783983080737653637287a132707031)) = box27686_20_gram898_run0 := by decide +kernel

private theorem box27686_20_gram898_run : box27686_20_gram897_left.bind (run row27686Orientation.signs 8 0x9783983080737653637287a132707031) = box27686_20_gram898_run0 :=
  box27686_20_gram898_run0_eq

private def box27686_20_gram898_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram898_run0 0 0 1 7 (-35859546445317) false).map Grid.toRows)
private def box27686_20_gram898_left : Option (Grid 12) := box27686_20_gram898_leftRows.map Grid.ofRows
private theorem box27686_20_gram898_left_eq : splitChild? row27686Orientation.signs box27686_20_gram898_run0 0 0 1 7 (-35859546445317) false = box27686_20_gram898_left := by decide +kernel

private def box27686_20_gram898_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram898_run0 0 0 1 7 (-35859546445317) true).map Grid.toRows)
private def box27686_20_gram898_right : Option (Grid 12) := box27686_20_gram898_rightRows.map Grid.ofRows
private theorem box27686_20_gram898_right_eq : splitChild? row27686Orientation.signs box27686_20_gram898_run0 0 0 1 7 (-35859546445317) true = box27686_20_gram898_right := by decide +kernel

private def box27686_20_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram898_left.bind (run row27686Orientation.signs 13 0x9871974171949174819397839183817387a19810917491738173))).map Grid.toRows)
private def box27686_20_gram899_run0 : Option (Grid 12) := box27686_20_gram899_run0Rows.map Grid.ofRows
private theorem box27686_20_gram899_run0_eq : (box27686_20_gram898_left.bind (run row27686Orientation.signs 13 0x9871974171949174819397839183817387a19810917491738173)) = box27686_20_gram899_run0 := by decide +kernel

private theorem box27686_20_gram899_run : box27686_20_gram898_left.bind (run row27686Orientation.signs 13 0x9871974171949174819397839183817387a19810917491738173) = box27686_20_gram899_run0 :=
  box27686_20_gram899_run0_eq

def box27686_20_gram899 : Tree 12 := .close 13 0x9871974171949174819397839183817387a19810917491738173
private theorem box27686_20_gram899_checked : box27686_20_gram899.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram898_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram899_run (by decide +kernel)

private def box27686_20_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram898_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b28582b6b586b2768673827352636372763263703210638721737632b7813210638721736372763263a8b184857385418490984086403210608764a54081a6718073a6537653637287a184a1849098302130321084a7b783b1838173217380737653637287a153713210b3a88173217376536372607275a1a4715471a3714071754170312130))).map Grid.toRows)
private def box27686_20_gram900_run0 : Option (Grid 12) := box27686_20_gram900_run0Rows.map Grid.ofRows
private theorem box27686_20_gram900_run0_eq : (box27686_20_gram898_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b28582b6b586b2768673827352636372763263703210638721737632b7813210638721736372763263a8b184857385418490984086403210608764a54081a6718073a6537653637287a184a1849098302130321084a7b783b1838173217380737653637287a153713210b3a88173217376536372607275a1a4715471a3714071754170312130)) = box27686_20_gram900_run0 := by decide +kernel

private def box27686_20_gram900_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram900_run0.bind (run row27686Orientation.signs 32 0x31203287218782b6b28582b6b586b2768673827352636372763263703210638721737632b7813210638721736372763263a8b184857385418490984086403210608764a54081a6718073a6537653))).map Grid.toRows)
private def box27686_20_gram900_run32 : Option (Grid 12) := box27686_20_gram900_run32Rows.map Grid.ofRows
private theorem box27686_20_gram900_run32_eq : (box27686_20_gram900_run0.bind (run row27686Orientation.signs 32 0x31203287218782b6b28582b6b586b2768673827352636372763263703210638721737632b7813210638721736372763263a8b184857385418490984086403210608764a54081a6718073a6537653)) = box27686_20_gram900_run32 := by decide +kernel

private def box27686_20_gram900_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram900_run32.bind (run row27686Orientation.signs 7 0x31203287218782b6b28582b6b586))).map Grid.toRows)
private def box27686_20_gram900_run64 : Option (Grid 12) := box27686_20_gram900_run64Rows.map Grid.ofRows
private theorem box27686_20_gram900_run64_eq : (box27686_20_gram900_run32.bind (run row27686Orientation.signs 7 0x31203287218782b6b28582b6b586)) = box27686_20_gram900_run64 := by decide +kernel

private theorem box27686_20_gram900_run : box27686_20_gram898_right.bind (run row27686Orientation.signs 71 0x31203287218782b6b28582b6b586b2768673827352636372763263703210638721737632b7813210638721736372763263a8b184857385418490984086403210608764a54081a6718073a6537653637287a184a1849098302130321084a7b783b1838173217380737653637287a153713210b3a88173217376536372607275a1a4715471a3714071754170312130) = box27686_20_gram900_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x31203287218782b6b28582b6b586b2768673827352636372763263703210638721737632b7813210638721736372763263a8b184857385418490984086403210608764a54081a6718073a6537653637287a184a1849098302130321084a7b783b1838173217380737653637287a153713210b3a88173217376536372607275a1a4715471a3714071754170312130 box27686_20_gram900_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x31203287218782b6b28582b6b586b2768673827352636372763263703210638721737632b7813210638721736372763263a8b184857385418490984086403210608764a54081a6718073a6537653 box27686_20_gram900_run32_eq (box27686_20_gram900_run64_eq))

def box27686_20_gram900 : Tree 12 := .close 71 0x31203287218782b6b28582b6b586b2768673827352636372763263703210638721737632b7813210638721736372763263a8b184857385418490984086403210608764a54081a6718073a6537653637287a184a1849098302130321084a7b783b1838173217380737653637287a153713210b3a88173217376536372607275a1a4715471a3714071754170312130
private theorem box27686_20_gram900_checked : box27686_20_gram900.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram898_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram900_run (by decide +kernel)

def box27686_20_gram898 : Tree 12 := .split 8 0x9783983080737653637287a132707031 1 7 (-35859546445317) box27686_20_gram899 box27686_20_gram900
private theorem box27686_20_gram898_checked : box27686_20_gram898.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram897_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram898_run box27686_20_gram898_left_eq box27686_20_gram898_right_eq box27686_20_gram899_checked box27686_20_gram900_checked

private def box27686_20_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram897_right.bind (run row27686Orientation.signs 8 0x6372983080737653637287a132707031))).map Grid.toRows)
private def box27686_20_gram901_run0 : Option (Grid 12) := box27686_20_gram901_run0Rows.map Grid.ofRows
private theorem box27686_20_gram901_run0_eq : (box27686_20_gram897_right.bind (run row27686Orientation.signs 8 0x6372983080737653637287a132707031)) = box27686_20_gram901_run0 := by decide +kernel

private theorem box27686_20_gram901_run : box27686_20_gram897_right.bind (run row27686Orientation.signs 8 0x6372983080737653637287a132707031) = box27686_20_gram901_run0 :=
  box27686_20_gram901_run0_eq

private def box27686_20_gram901_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram901_run0 0 0 1 7 (-35859546445317) false).map Grid.toRows)
private def box27686_20_gram901_left : Option (Grid 12) := box27686_20_gram901_leftRows.map Grid.ofRows
private theorem box27686_20_gram901_left_eq : splitChild? row27686Orientation.signs box27686_20_gram901_run0 0 0 1 7 (-35859546445317) false = box27686_20_gram901_left := by decide +kernel

private def box27686_20_gram901_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram901_run0 0 0 1 7 (-35859546445317) true).map Grid.toRows)
private def box27686_20_gram901_right : Option (Grid 12) := box27686_20_gram901_rightRows.map Grid.ofRows
private theorem box27686_20_gram901_right_eq : splitChild? row27686Orientation.signs box27686_20_gram901_run0 0 0 1 7 (-35859546445317) true = box27686_20_gram901_right := by decide +kernel

private def box27686_20_gram902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram901_left.bind (run row27686Orientation.signs 17 0x98719741719491748193978391839831973191809810917497838173807387a17031))).map Grid.toRows)
private def box27686_20_gram902_run0 : Option (Grid 12) := box27686_20_gram902_run0Rows.map Grid.ofRows
private theorem box27686_20_gram902_run0_eq : (box27686_20_gram901_left.bind (run row27686Orientation.signs 17 0x98719741719491748193978391839831973191809810917497838173807387a17031)) = box27686_20_gram902_run0 := by decide +kernel

private theorem box27686_20_gram902_run : box27686_20_gram901_left.bind (run row27686Orientation.signs 17 0x98719741719491748193978391839831973191809810917497838173807387a17031) = box27686_20_gram902_run0 :=
  box27686_20_gram902_run0_eq

def box27686_20_gram902 : Tree 12 := .close 17 0x98719741719491748193978391839831973191809810917497838173807387a17031
private theorem box27686_20_gram902_checked : box27686_20_gram902.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram901_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram902_run (by decide +kernel)

private def box27686_20_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram901_right.bind (run row27686Orientation.signs 19 0x64a581738073a653765353717541849063703270b3a8847376536072a4715471a37140717031))).map Grid.toRows)
private def box27686_20_gram903_run0 : Option (Grid 12) := box27686_20_gram903_run0Rows.map Grid.ofRows
private theorem box27686_20_gram903_run0_eq : (box27686_20_gram901_right.bind (run row27686Orientation.signs 19 0x64a581738073a653765353717541849063703270b3a8847376536072a4715471a37140717031)) = box27686_20_gram903_run0 := by decide +kernel

private theorem box27686_20_gram903_run : box27686_20_gram901_right.bind (run row27686Orientation.signs 19 0x64a581738073a653765353717541849063703270b3a8847376536072a4715471a37140717031) = box27686_20_gram903_run0 :=
  box27686_20_gram903_run0_eq

private def box27686_20_gram903_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram903_run0 0 0 1 10 (35859546445316) false).map Grid.toRows)
private def box27686_20_gram903_left : Option (Grid 12) := box27686_20_gram903_leftRows.map Grid.ofRows
private theorem box27686_20_gram903_left_eq : splitChild? row27686Orientation.signs box27686_20_gram903_run0 0 0 1 10 (35859546445316) false = box27686_20_gram903_left := by decide +kernel

private def box27686_20_gram903_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram903_run0 0 0 1 10 (35859546445316) true).map Grid.toRows)
private def box27686_20_gram903_right : Option (Grid 12) := box27686_20_gram903_rightRows.map Grid.ofRows
private theorem box27686_20_gram903_right_eq : splitChild? row27686Orientation.signs box27686_20_gram903_run0 0 0 1 10 (35859546445316) true = box27686_20_gram903_right := by decide +kernel

private def box27686_20_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram903_left.bind (run row27686Orientation.signs 32 0x409898b698409640864096b8608764a5a653763284a140815371a45184906370984086406387608764a5637581738073a653765387a175a184a154a1a471a371a45163708640))).map Grid.toRows)
private def box27686_20_gram904_run0 : Option (Grid 12) := box27686_20_gram904_run0Rows.map Grid.ofRows
private theorem box27686_20_gram904_run0_eq : (box27686_20_gram903_left.bind (run row27686Orientation.signs 32 0x409898b698409640864096b8608764a5a653763284a140815371a45184906370984086406387608764a5637581738073a653765387a175a184a154a1a471a371a45163708640)) = box27686_20_gram904_run0 := by decide +kernel

private def box27686_20_gram904_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram904_run0.bind (run row27686Orientation.signs 3 0x409898b69840))).map Grid.toRows)
private def box27686_20_gram904_run32 : Option (Grid 12) := box27686_20_gram904_run32Rows.map Grid.ofRows
private theorem box27686_20_gram904_run32_eq : (box27686_20_gram904_run0.bind (run row27686Orientation.signs 3 0x409898b69840)) = box27686_20_gram904_run32 := by decide +kernel

private theorem box27686_20_gram904_run : box27686_20_gram903_left.bind (run row27686Orientation.signs 35 0x409898b698409640864096b8608764a5a653763284a140815371a45184906370984086406387608764a5637581738073a653765387a175a184a154a1a471a371a45163708640) = box27686_20_gram904_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x409898b698409640864096b8608764a5a653763284a140815371a45184906370984086406387608764a5637581738073a653765387a175a184a154a1a471a371a45163708640 box27686_20_gram904_run0_eq (box27686_20_gram904_run32_eq)

def box27686_20_gram904 : Tree 12 := .close 35 0x409898b698409640864096b8608764a5a653763284a140815371a45184906370984086406387608764a5637581738073a653765387a175a184a154a1a471a371a45163708640
private theorem box27686_20_gram904_checked : box27686_20_gram904.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram903_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram904_run (by decide +kernel)

private def box27686_20_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram903_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b285b2538640608782b6b586528664a585738273a653b253763285a1408184906370864063876087b58664a58073a653763287a184a14081849063709840864063a8608764a5a6858573527381738073a653765385a140818571547153718490637098408640608764a5a653765387a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_20_gram905_run0 : Option (Grid 12) := box27686_20_gram905_run0Rows.map Grid.ofRows
private theorem box27686_20_gram905_run0_eq : (box27686_20_gram903_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b285b2538640608782b6b586528664a585738273a653b253763285a1408184906370864063876087b58664a58073a653763287a184a14081849063709840864063a8608764a5a6858573527381738073a653765385a140818571547153718490637098408640608764a5a653765387a175a184a154a1a471a371)) = box27686_20_gram905_run0 := by decide +kernel

private def box27686_20_gram905_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram905_run0.bind (run row27686Orientation.signs 32 0x31203287218782b6b285b2538640608782b6b586528664a585738273a653b253763285a1408184906370864063876087b58664a58073a653763287a184a140818490))).map Grid.toRows)
private def box27686_20_gram905_run32 : Option (Grid 12) := box27686_20_gram905_run32Rows.map Grid.ofRows
private theorem box27686_20_gram905_run32_eq : (box27686_20_gram905_run0.bind (run row27686Orientation.signs 32 0x31203287218782b6b285b2538640608782b6b586528664a585738273a653b253763285a1408184906370864063876087b58664a58073a653763287a184a140818490)) = box27686_20_gram905_run32 := by decide +kernel

private def box27686_20_gram905_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram905_run32.bind (run row27686Orientation.signs 1 0x3120))).map Grid.toRows)
private def box27686_20_gram905_run64 : Option (Grid 12) := box27686_20_gram905_run64Rows.map Grid.ofRows
private theorem box27686_20_gram905_run64_eq : (box27686_20_gram905_run32.bind (run row27686Orientation.signs 1 0x3120)) = box27686_20_gram905_run64 := by decide +kernel

private theorem box27686_20_gram905_run : box27686_20_gram903_right.bind (run row27686Orientation.signs 65 0x31203287218782b6b285b2538640608782b6b586528664a585738273a653b253763285a1408184906370864063876087b58664a58073a653763287a184a14081849063709840864063a8608764a5a6858573527381738073a653765385a140818571547153718490637098408640608764a5a653765387a175a184a154a1a471a371) = box27686_20_gram905_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x31203287218782b6b285b2538640608782b6b586528664a585738273a653b253763285a1408184906370864063876087b58664a58073a653763287a184a14081849063709840864063a8608764a5a6858573527381738073a653765385a140818571547153718490637098408640608764a5a653765387a175a184a154a1a471a371 box27686_20_gram905_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x31203287218782b6b285b2538640608782b6b586528664a585738273a653b253763285a1408184906370864063876087b58664a58073a653763287a184a140818490 box27686_20_gram905_run32_eq (box27686_20_gram905_run64_eq))

def box27686_20_gram905 : Tree 12 := .close 65 0x31203287218782b6b285b2538640608782b6b586528664a585738273a653b253763285a1408184906370864063876087b58664a58073a653763287a184a14081849063709840864063a8608764a5a6858573527381738073a653765385a140818571547153718490637098408640608764a5a653765387a175a184a154a1a471a371
private theorem box27686_20_gram905_checked : box27686_20_gram905.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram903_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram905_run (by decide +kernel)

def box27686_20_gram903 : Tree 12 := .split 19 0x64a581738073a653765353717541849063703270b3a8847376536072a4715471a37140717031 1 10 (35859546445316) box27686_20_gram904 box27686_20_gram905
private theorem box27686_20_gram903_checked : box27686_20_gram903.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram901_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram903_run box27686_20_gram903_left_eq box27686_20_gram903_right_eq box27686_20_gram904_checked box27686_20_gram905_checked

def box27686_20_gram901 : Tree 12 := .split 8 0x6372983080737653637287a132707031 1 7 (-35859546445317) box27686_20_gram902 box27686_20_gram903
private theorem box27686_20_gram901_checked : box27686_20_gram901.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram897_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram901_run box27686_20_gram901_left_eq box27686_20_gram901_right_eq box27686_20_gram902_checked box27686_20_gram903_checked

def box27686_20_gram897 : Tree 12 := .split 1 0x75a1 3 7 (76987106416912) box27686_20_gram898 box27686_20_gram901
theorem box27686_20_gram897_checked : box27686_20_gram897.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram896_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram897_run box27686_20_gram897_left_eq box27686_20_gram897_right_eq box27686_20_gram898_checked box27686_20_gram901_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
