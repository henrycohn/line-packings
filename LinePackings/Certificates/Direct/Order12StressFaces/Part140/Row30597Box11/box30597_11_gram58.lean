module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box11.Bounds

/-! # Gram checks for row 30597 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30597_11_gram58_run : box30597_11_gram40_right.bind (run row30597Orientation.signs 0 0x0) = box30597_11_gram40_right :=
  run_from_zero row30597Orientation.signs 0 box30597_11_gram40_right

private def box30597_11_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram40_right 0 0 1 2 (141850756277336) false).map Grid.toRows)
private def box30597_11_gram58_left : Option (Grid 12) := box30597_11_gram58_leftRows.map Grid.ofRows
private theorem box30597_11_gram58_left_eq : splitChild? row30597Orientation.signs box30597_11_gram40_right 0 0 1 2 (141850756277336) false = box30597_11_gram58_left := by decide +kernel

private def box30597_11_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram40_right 0 0 1 2 (141850756277336) true).map Grid.toRows)
private def box30597_11_gram58_right : Option (Grid 12) := box30597_11_gram58_rightRows.map Grid.ofRows
private theorem box30597_11_gram58_right_eq : splitChild? row30597Orientation.signs box30597_11_gram40_right 0 0 1 2 (141850756277336) true = box30597_11_gram58_right := by decide +kernel

private def box30597_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram58_left.bind (run row30597Orientation.signs 2 0x54717152))).map Grid.toRows)
private def box30597_11_gram59_run0 : Option (Grid 12) := box30597_11_gram59_run0Rows.map Grid.ofRows
private theorem box30597_11_gram59_run0_eq : (box30597_11_gram58_left.bind (run row30597Orientation.signs 2 0x54717152)) = box30597_11_gram59_run0 := by decide +kernel

private theorem box30597_11_gram59_run : box30597_11_gram58_left.bind (run row30597Orientation.signs 2 0x54717152) = box30597_11_gram59_run0 :=
  box30597_11_gram59_run0_eq

private def box30597_11_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram59_run0 0 0 1 10 (191203019306676) false).map Grid.toRows)
private def box30597_11_gram59_left : Option (Grid 12) := box30597_11_gram59_leftRows.map Grid.ofRows
private theorem box30597_11_gram59_left_eq : splitChild? row30597Orientation.signs box30597_11_gram59_run0 0 0 1 10 (191203019306676) false = box30597_11_gram59_left := by decide +kernel

private def box30597_11_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram59_run0 0 0 1 10 (191203019306676) true).map Grid.toRows)
private def box30597_11_gram59_right : Option (Grid 12) := box30597_11_gram59_rightRows.map Grid.ofRows
private theorem box30597_11_gram59_right_eq : splitChild? row30597Orientation.signs box30597_11_gram59_run0 0 0 1 10 (191203019306676) true = box30597_11_gram59_right := by decide +kernel

private theorem box30597_11_gram60_run : box30597_11_gram59_left.bind (run row30597Orientation.signs 0 0x0) = box30597_11_gram59_left :=
  run_from_zero row30597Orientation.signs 0 box30597_11_gram59_left

private def box30597_11_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram59_left 0 0 1 2 (127265493931334) false).map Grid.toRows)
private def box30597_11_gram60_left : Option (Grid 12) := box30597_11_gram60_leftRows.map Grid.ofRows
private theorem box30597_11_gram60_left_eq : splitChild? row30597Orientation.signs box30597_11_gram59_left 0 0 1 2 (127265493931334) false = box30597_11_gram60_left := by decide +kernel

private def box30597_11_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram59_left 0 0 1 2 (127265493931334) true).map Grid.toRows)
private def box30597_11_gram60_right : Option (Grid 12) := box30597_11_gram60_rightRows.map Grid.ofRows
private theorem box30597_11_gram60_right_eq : splitChild? row30597Orientation.signs box30597_11_gram59_left 0 0 1 2 (127265493931334) true = box30597_11_gram60_right := by decide +kernel

private def box30597_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram60_left.bind (run row30597Orientation.signs 32 0xa675a6b0a78080a7b093806363b1b361a78086706370b160316073a890b6b093806363b131609630a320321090b7b093904363b1b3613270316043b963b1b361637073a8a37073a863716351a370537073a89764b4a2a421a32053203120407664754275a4b2b4715471b761b061a751327064104075b1a2a7627152615270526052a251a051a6215021))).map Grid.toRows)
private def box30597_11_gram61_run0 : Option (Grid 12) := box30597_11_gram61_run0Rows.map Grid.ofRows
private theorem box30597_11_gram61_run0_eq : (box30597_11_gram60_left.bind (run row30597Orientation.signs 32 0xa675a6b0a78080a7b093806363b1b361a78086706370b160316073a890b6b093806363b131609630a320321090b7b093904363b1b3613270316043b963b1b361637073a8a37073a863716351a370537073a89764b4a2a421a32053203120407664754275a4b2b4715471b761b061a751327064104075b1a2a7627152615270526052a251a051a6215021)) = box30597_11_gram61_run0 := by decide +kernel

private def box30597_11_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram61_run0.bind (run row30597Orientation.signs 32 0xa675a6b0a78080a7b093806363b1b361a78086706370b160316073a890b6b093806363b131609630a320321090b7b093904363b1b3613270316043b963b1b361637073a8a37073a86371))).map Grid.toRows)
private def box30597_11_gram61_run32 : Option (Grid 12) := box30597_11_gram61_run32Rows.map Grid.ofRows
private theorem box30597_11_gram61_run32_eq : (box30597_11_gram61_run0.bind (run row30597Orientation.signs 32 0xa675a6b0a78080a7b093806363b1b361a78086706370b160316073a890b6b093806363b131609630a320321090b7b093904363b1b3613270316043b963b1b361637073a8a37073a86371)) = box30597_11_gram61_run32 := by decide +kernel

private def box30597_11_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram61_run32.bind (run row30597Orientation.signs 5 0xa675a6b0a78080a7b093))).map Grid.toRows)
private def box30597_11_gram61_run64 : Option (Grid 12) := box30597_11_gram61_run64Rows.map Grid.ofRows
private theorem box30597_11_gram61_run64_eq : (box30597_11_gram61_run32.bind (run row30597Orientation.signs 5 0xa675a6b0a78080a7b093)) = box30597_11_gram61_run64 := by decide +kernel

private theorem box30597_11_gram61_run : box30597_11_gram60_left.bind (run row30597Orientation.signs 69 0xa675a6b0a78080a7b093806363b1b361a78086706370b160316073a890b6b093806363b131609630a320321090b7b093904363b1b3613270316043b963b1b361637073a8a37073a863716351a370537073a89764b4a2a421a32053203120407664754275a4b2b4715471b761b061a751327064104075b1a2a7627152615270526052a251a051a6215021) = box30597_11_gram61_run64 :=
  run_from_eq row30597Orientation.signs 32 37 0xa675a6b0a78080a7b093806363b1b361a78086706370b160316073a890b6b093806363b131609630a320321090b7b093904363b1b3613270316043b963b1b361637073a8a37073a863716351a370537073a89764b4a2a421a32053203120407664754275a4b2b4715471b761b061a751327064104075b1a2a7627152615270526052a251a051a6215021 box30597_11_gram61_run0_eq (run_from_eq row30597Orientation.signs 32 5 0xa675a6b0a78080a7b093806363b1b361a78086706370b160316073a890b6b093806363b131609630a320321090b7b093904363b1b3613270316043b963b1b361637073a8a37073a86371 box30597_11_gram61_run32_eq (box30597_11_gram61_run64_eq))

def box30597_11_gram61 : Tree 12 := .close 69 0xa675a6b0a78080a7b093806363b1b361a78086706370b160316073a890b6b093806363b131609630a320321090b7b093904363b1b3613270316043b963b1b361637073a8a37073a863716351a370537073a89764b4a2a421a32053203120407664754275a4b2b4715471b761b061a751327064104075b1a2a7627152615270526052a251a051a6215021
private theorem box30597_11_gram61_checked : box30597_11_gram61.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram60_left = true :=
  Tree.checkToFrom_close_eq box30597_11_gram61_run (by decide +kernel)

private def box30597_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram60_right.bind (run row30597Orientation.signs 32 0xa08780637063a76263b18671a6b0b160816031603120a26580b3b0738063b1a263b1b861b761a6b073b0b2a0b37063703270b760b1603160b07363b1b37063703170312073a8a675b0838671b861b370a370327073a881a780a781a5a785a37085ba73a8b86181a781a5a78585bab861a370816073a880a781a5a78585bab8618160a32080a7b576b761b061a751a6213270b1a2b0a27152615270526052a251a05150213210))).map Grid.toRows)
private def box30597_11_gram62_run0 : Option (Grid 12) := box30597_11_gram62_run0Rows.map Grid.ofRows
private theorem box30597_11_gram62_run0_eq : (box30597_11_gram60_right.bind (run row30597Orientation.signs 32 0xa08780637063a76263b18671a6b0b160816031603120a26580b3b0738063b1a263b1b861b761a6b073b0b2a0b37063703270b760b1603160b07363b1b37063703170312073a8a675b0838671b861b370a370327073a881a780a781a5a785a37085ba73a8b86181a781a5a78585bab861a370816073a880a781a5a78585bab8618160a32080a7b576b761b061a751a6213270b1a2b0a27152615270526052a251a05150213210)) = box30597_11_gram62_run0 := by decide +kernel

private def box30597_11_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram62_run0.bind (run row30597Orientation.signs 32 0xa08780637063a76263b18671a6b0b160816031603120a26580b3b0738063b1a263b1b861b761a6b073b0b2a0b37063703270b760b1603160b07363b1b37063703170312073a8a675b0838671b861b370a370327073a881a780a781a5a785a37085ba73a8b861))).map Grid.toRows)
private def box30597_11_gram62_run32 : Option (Grid 12) := box30597_11_gram62_run32Rows.map Grid.ofRows
private theorem box30597_11_gram62_run32_eq : (box30597_11_gram62_run0.bind (run row30597Orientation.signs 32 0xa08780637063a76263b18671a6b0b160816031603120a26580b3b0738063b1a263b1b861b761a6b073b0b2a0b37063703270b760b1603160b07363b1b37063703170312073a8a675b0838671b861b370a370327073a881a780a781a5a785a37085ba73a8b861)) = box30597_11_gram62_run32 := by decide +kernel

private def box30597_11_gram62_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram62_run32.bind (run row30597Orientation.signs 19 0xa08780637063a76263b18671a6b0b160816031603120a26580b3b0738063b1a263b1b861b761))).map Grid.toRows)
private def box30597_11_gram62_run64 : Option (Grid 12) := box30597_11_gram62_run64Rows.map Grid.ofRows
private theorem box30597_11_gram62_run64_eq : (box30597_11_gram62_run32.bind (run row30597Orientation.signs 19 0xa08780637063a76263b18671a6b0b160816031603120a26580b3b0738063b1a263b1b861b761)) = box30597_11_gram62_run64 := by decide +kernel

private theorem box30597_11_gram62_run : box30597_11_gram60_right.bind (run row30597Orientation.signs 83 0xa08780637063a76263b18671a6b0b160816031603120a26580b3b0738063b1a263b1b861b761a6b073b0b2a0b37063703270b760b1603160b07363b1b37063703170312073a8a675b0838671b861b370a370327073a881a780a781a5a785a37085ba73a8b86181a781a5a78585bab861a370816073a880a781a5a78585bab8618160a32080a7b576b761b061a751a6213270b1a2b0a27152615270526052a251a05150213210) = box30597_11_gram62_run64 :=
  run_from_eq row30597Orientation.signs 32 51 0xa08780637063a76263b18671a6b0b160816031603120a26580b3b0738063b1a263b1b861b761a6b073b0b2a0b37063703270b760b1603160b07363b1b37063703170312073a8a675b0838671b861b370a370327073a881a780a781a5a785a37085ba73a8b86181a781a5a78585bab861a370816073a880a781a5a78585bab8618160a32080a7b576b761b061a751a6213270b1a2b0a27152615270526052a251a05150213210 box30597_11_gram62_run0_eq (run_from_eq row30597Orientation.signs 32 19 0xa08780637063a76263b18671a6b0b160816031603120a26580b3b0738063b1a263b1b861b761a6b073b0b2a0b37063703270b760b1603160b07363b1b37063703170312073a8a675b0838671b861b370a370327073a881a780a781a5a785a37085ba73a8b861 box30597_11_gram62_run32_eq (box30597_11_gram62_run64_eq))

def box30597_11_gram62 : Tree 12 := .close 83 0xa08780637063a76263b18671a6b0b160816031603120a26580b3b0738063b1a263b1b861b761a6b073b0b2a0b37063703270b760b1603160b07363b1b37063703170312073a8a675b0838671b861b370a370327073a881a780a781a5a785a37085ba73a8b86181a781a5a78585bab861a370816073a880a781a5a78585bab8618160a32080a7b576b761b061a751a6213270b1a2b0a27152615270526052a251a05150213210
private theorem box30597_11_gram62_checked : box30597_11_gram62.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram60_right = true :=
  Tree.checkToFrom_close_eq box30597_11_gram62_run (by decide +kernel)

def box30597_11_gram60 : Tree 12 := .split 0 0x0 1 2 (127265493931334) box30597_11_gram61 box30597_11_gram62
private theorem box30597_11_gram60_checked : box30597_11_gram60.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram59_left = true :=
  Tree.checkToFrom_split_eq box30597_11_gram60_run box30597_11_gram60_left_eq box30597_11_gram60_right_eq box30597_11_gram61_checked box30597_11_gram62_checked

private theorem box30597_11_gram63_run : box30597_11_gram59_right.bind (run row30597Orientation.signs 0 0x0) = box30597_11_gram59_right :=
  run_from_zero row30597Orientation.signs 0 box30597_11_gram59_right

private def box30597_11_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram59_right 0 0 1 2 (127265493931334) false).map Grid.toRows)
private def box30597_11_gram63_left : Option (Grid 12) := box30597_11_gram63_leftRows.map Grid.ofRows
private theorem box30597_11_gram63_left_eq : splitChild? row30597Orientation.signs box30597_11_gram59_right 0 0 1 2 (127265493931334) false = box30597_11_gram63_left := by decide +kernel

private def box30597_11_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram59_right 0 0 1 2 (127265493931334) true).map Grid.toRows)
private def box30597_11_gram63_right : Option (Grid 12) := box30597_11_gram63_rightRows.map Grid.ofRows
private theorem box30597_11_gram63_right_eq : splitChild? row30597Orientation.signs box30597_11_gram59_right 0 0 1 2 (127265493931334) true = box30597_11_gram63_right := by decide +kernel

private def box30597_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram63_left.bind (run row30597Orientation.signs 29 0x90b7b093b370327073a890b79764a320312085ba64755471b861b761a751b5213270816064104075b1a2b0a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_11_gram64_run0 : Option (Grid 12) := box30597_11_gram64_run0Rows.map Grid.ofRows
private theorem box30597_11_gram64_run0_eq : (box30597_11_gram63_left.bind (run row30597Orientation.signs 29 0x90b7b093b370327073a890b79764a320312085ba64755471b861b761a751b5213270816064104075b1a2b0a27152615270526052a251a0515021)) = box30597_11_gram64_run0 := by decide +kernel

private theorem box30597_11_gram64_run : box30597_11_gram63_left.bind (run row30597Orientation.signs 29 0x90b7b093b370327073a890b79764a320312085ba64755471b861b761a751b5213270816064104075b1a2b0a27152615270526052a251a0515021) = box30597_11_gram64_run0 :=
  box30597_11_gram64_run0_eq

private def box30597_11_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram64_run0 0 0 1 10 (199712066664191) false).map Grid.toRows)
private def box30597_11_gram64_left : Option (Grid 12) := box30597_11_gram64_leftRows.map Grid.ofRows
private theorem box30597_11_gram64_left_eq : splitChild? row30597Orientation.signs box30597_11_gram64_run0 0 0 1 10 (199712066664191) false = box30597_11_gram64_left := by decide +kernel

private def box30597_11_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram64_run0 0 0 1 10 (199712066664191) true).map Grid.toRows)
private def box30597_11_gram64_right : Option (Grid 12) := box30597_11_gram64_rightRows.map Grid.ofRows
private theorem box30597_11_gram64_right_eq : splitChild? row30597Orientation.signs box30597_11_gram64_run0 0 0 1 10 (199712066664191) true = box30597_11_gram64_right := by decide +kernel

private def box30597_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram64_left.bind (run row30597Orientation.signs 32 0xb760b73060ba73a870a8a387a087b0a6a675b07380637063a76263b1a361a6b0a78086706370b7607360b160316073a880a7a387a785b0938063b1a2b0a263b1b361a361b261a6b0867063707360b160316085ba73a880a790b6b093806363b1b861b361a37063707360b1603160963073a890b781a7a785b09363b1b370a3706370316085ba73a890b7b09363b1b861b761b370a370b560816073a890b780a781a5b093b1a2b0a2a762a751a251a051a621b3706370a320))).map Grid.toRows)
private def box30597_11_gram65_run0 : Option (Grid 12) := box30597_11_gram65_run0Rows.map Grid.ofRows
private theorem box30597_11_gram65_run0_eq : (box30597_11_gram64_left.bind (run row30597Orientation.signs 32 0xb760b73060ba73a870a8a387a087b0a6a675b07380637063a76263b1a361a6b0a78086706370b7607360b160316073a880a7a387a785b0938063b1a2b0a263b1b361a361b261a6b0867063707360b160316085ba73a880a790b6b093806363b1b861b361a37063707360b1603160963073a890b781a7a785b09363b1b370a3706370316085ba73a890b7b09363b1b861b761b370a370b560816073a890b780a781a5b093b1a2b0a2a762a751a251a051a621b3706370a320)) = box30597_11_gram65_run0 := by decide +kernel

private def box30597_11_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram65_run0.bind (run row30597Orientation.signs 32 0xb760b73060ba73a870a8a387a087b0a6a675b07380637063a76263b1a361a6b0a78086706370b7607360b160316073a880a7a387a785b0938063b1a2b0a263b1b361a361b261a6b0867063707360b160316085ba73a880a790b6b093806363b1b861b361a37063707360b1603160963073a890b781a7a785))).map Grid.toRows)
private def box30597_11_gram65_run32 : Option (Grid 12) := box30597_11_gram65_run32Rows.map Grid.ofRows
private theorem box30597_11_gram65_run32_eq : (box30597_11_gram65_run0.bind (run row30597Orientation.signs 32 0xb760b73060ba73a870a8a387a087b0a6a675b07380637063a76263b1a361a6b0a78086706370b7607360b160316073a880a7a387a785b0938063b1a2b0a263b1b361a361b261a6b0867063707360b160316085ba73a880a790b6b093806363b1b861b361a37063707360b1603160963073a890b781a7a785)) = box30597_11_gram65_run32 := by decide +kernel

private def box30597_11_gram65_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram65_run32.bind (run row30597Orientation.signs 28 0xb760b73060ba73a870a8a387a087b0a6a675b07380637063a76263b1a361a6b0a78086706370b7607360b160316073a880a7a387a785b093))).map Grid.toRows)
private def box30597_11_gram65_run64 : Option (Grid 12) := box30597_11_gram65_run64Rows.map Grid.ofRows
private theorem box30597_11_gram65_run64_eq : (box30597_11_gram65_run32.bind (run row30597Orientation.signs 28 0xb760b73060ba73a870a8a387a087b0a6a675b07380637063a76263b1a361a6b0a78086706370b7607360b160316073a880a7a387a785b093)) = box30597_11_gram65_run64 := by decide +kernel

private theorem box30597_11_gram65_run : box30597_11_gram64_left.bind (run row30597Orientation.signs 92 0xb760b73060ba73a870a8a387a087b0a6a675b07380637063a76263b1a361a6b0a78086706370b7607360b160316073a880a7a387a785b0938063b1a2b0a263b1b361a361b261a6b0867063707360b160316085ba73a880a790b6b093806363b1b861b361a37063707360b1603160963073a890b781a7a785b09363b1b370a3706370316085ba73a890b7b09363b1b861b761b370a370b560816073a890b780a781a5b093b1a2b0a2a762a751a251a051a621b3706370a320) = box30597_11_gram65_run64 :=
  run_from_eq row30597Orientation.signs 32 60 0xb760b73060ba73a870a8a387a087b0a6a675b07380637063a76263b1a361a6b0a78086706370b7607360b160316073a880a7a387a785b0938063b1a2b0a263b1b361a361b261a6b0867063707360b160316085ba73a880a790b6b093806363b1b861b361a37063707360b1603160963073a890b781a7a785b09363b1b370a3706370316085ba73a890b7b09363b1b861b761b370a370b560816073a890b780a781a5b093b1a2b0a2a762a751a251a051a621b3706370a320 box30597_11_gram65_run0_eq (run_from_eq row30597Orientation.signs 32 28 0xb760b73060ba73a870a8a387a087b0a6a675b07380637063a76263b1a361a6b0a78086706370b7607360b160316073a880a7a387a785b0938063b1a2b0a263b1b361a361b261a6b0867063707360b160316085ba73a880a790b6b093806363b1b861b361a37063707360b1603160963073a890b781a7a785 box30597_11_gram65_run32_eq (box30597_11_gram65_run64_eq))

def box30597_11_gram65 : Tree 12 := .close 92 0xb760b73060ba73a870a8a387a087b0a6a675b07380637063a76263b1a361a6b0a78086706370b7607360b160316073a880a7a387a785b0938063b1a2b0a263b1b361a361b261a6b0867063707360b160316085ba73a880a790b6b093806363b1b861b361a37063707360b1603160963073a890b781a7a785b09363b1b370a3706370316085ba73a890b7b09363b1b861b761b370a370b560816073a890b780a781a5b093b1a2b0a2a762a751a251a051a621b3706370a320
private theorem box30597_11_gram65_checked : box30597_11_gram65.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram64_left = true :=
  Tree.checkToFrom_close_eq box30597_11_gram65_run (by decide +kernel)

private def box30597_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram64_right.bind (run row30597Orientation.signs 32 0x32ba43b9a3b753b771a5a785738543858475a265b4938453b4a25471b261a751a6b0b370a37053703270b760b16085ba43b953b7b5a671a5a78573854385a675a47584754275a265b493b073b4a2b0a25471b861b261a751a6b0b8a0b3705370b760b560b16043b953b785a7b5a681a571a5a78573854385a6758675a475847542758175a265b073b4a2b1a25471b261a7518051a6b05370b76085a781a571a5a7857385a675a4758175b093b3705370b760b560b16090b785a7a7857385b093b3705370b76073a890b785a7a785b093b370a370b76073a890b785a7a785b093b370a37073a890b785a7a785b093b370a37085ba73a890b7a785b86185a781a781a5a785a32085bab093b861b7613270b560816073a890b780a781a5b093b1a2b0a2a751a451a251a051a621b370))).map Grid.toRows)
private def box30597_11_gram66_run0 : Option (Grid 12) := box30597_11_gram66_run0Rows.map Grid.ofRows
private theorem box30597_11_gram66_run0_eq : (box30597_11_gram64_right.bind (run row30597Orientation.signs 32 0x32ba43b9a3b753b771a5a785738543858475a265b4938453b4a25471b261a751a6b0b370a37053703270b760b16085ba43b953b7b5a671a5a78573854385a675a47584754275a265b493b073b4a2b0a25471b861b261a751a6b0b8a0b3705370b760b560b16043b953b785a7b5a681a571a5a78573854385a6758675a475847542758175a265b073b4a2b1a25471b261a7518051a6b05370b76085a781a571a5a7857385a675a4758175b093b3705370b760b560b16090b785a7a7857385b093b3705370b76073a890b785a7a785b093b370a370b76073a890b785a7a785b093b370a37073a890b785a7a785b093b370a37085ba73a890b7a785b86185a781a781a5a785a32085bab093b861b7613270b560816073a890b780a781a5b093b1a2b0a2a751a451a251a051a621b370)) = box30597_11_gram66_run0 := by decide +kernel

private def box30597_11_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram66_run0.bind (run row30597Orientation.signs 32 0x32ba43b9a3b753b771a5a785738543858475a265b4938453b4a25471b261a751a6b0b370a37053703270b760b16085ba43b953b7b5a671a5a78573854385a675a47584754275a265b493b073b4a2b0a25471b861b261a751a6b0b8a0b3705370b760b560b16043b953b785a7b5a681a571a5a78573854385a6758675a475847542758175a265b073b4a2b1a25471b261a7518051a6b05370b76085a781a571a5a7857385a675a4758175b093b3705370b760b560b16090b785a7a7857385b093b3705370b76073a890b785a7a785b093b370a370b76073a890b785a7a785b093b370a37073a890b785a7a785b093))).map Grid.toRows)
private def box30597_11_gram66_run32 : Option (Grid 12) := box30597_11_gram66_run32Rows.map Grid.ofRows
private theorem box30597_11_gram66_run32_eq : (box30597_11_gram66_run0.bind (run row30597Orientation.signs 32 0x32ba43b9a3b753b771a5a785738543858475a265b4938453b4a25471b261a751a6b0b370a37053703270b760b16085ba43b953b7b5a671a5a78573854385a675a47584754275a265b493b073b4a2b0a25471b861b261a751a6b0b8a0b3705370b760b560b16043b953b785a7b5a681a571a5a78573854385a6758675a475847542758175a265b073b4a2b1a25471b261a7518051a6b05370b76085a781a571a5a7857385a675a4758175b093b3705370b760b560b16090b785a7a7857385b093b3705370b76073a890b785a7a785b093b370a370b76073a890b785a7a785b093b370a37073a890b785a7a785b093)) = box30597_11_gram66_run32 := by decide +kernel

private def box30597_11_gram66_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram66_run32.bind (run row30597Orientation.signs 32 0x32ba43b9a3b753b771a5a785738543858475a265b4938453b4a25471b261a751a6b0b370a37053703270b760b16085ba43b953b7b5a671a5a78573854385a675a47584754275a265b493b073b4a2b0a25471b861b261a751a6b0b8a0b3705370b760b560b16043b953b785a7b5a681a571a5a78573854385a6758675a475847542758175a265b073b4a2b1a25471b261a7518051a6b05370b76085a781a571a5a7857385a675a4758175b093b370))).map Grid.toRows)
private def box30597_11_gram66_run64 : Option (Grid 12) := box30597_11_gram66_run64Rows.map Grid.ofRows
private theorem box30597_11_gram66_run64_eq : (box30597_11_gram66_run32.bind (run row30597Orientation.signs 32 0x32ba43b9a3b753b771a5a785738543858475a265b4938453b4a25471b261a751a6b0b370a37053703270b760b16085ba43b953b7b5a671a5a78573854385a675a47584754275a265b493b073b4a2b0a25471b861b261a751a6b0b8a0b3705370b760b560b16043b953b785a7b5a681a571a5a78573854385a6758675a475847542758175a265b073b4a2b1a25471b261a7518051a6b05370b76085a781a571a5a7857385a675a4758175b093b370)) = box30597_11_gram66_run64 := by decide +kernel

private def box30597_11_gram66_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram66_run64.bind (run row30597Orientation.signs 32 0x32ba43b9a3b753b771a5a785738543858475a265b4938453b4a25471b261a751a6b0b370a37053703270b760b16085ba43b953b7b5a671a5a78573854385a675a47584754275a265b493b073b4a2b0a25471b861b261a751a6b0b8a0b3705370b760b560b16043b953b785a7b5a6))).map Grid.toRows)
private def box30597_11_gram66_run96 : Option (Grid 12) := box30597_11_gram66_run96Rows.map Grid.ofRows
private theorem box30597_11_gram66_run96_eq : (box30597_11_gram66_run64.bind (run row30597Orientation.signs 32 0x32ba43b9a3b753b771a5a785738543858475a265b4938453b4a25471b261a751a6b0b370a37053703270b760b16085ba43b953b7b5a671a5a78573854385a675a47584754275a265b493b073b4a2b0a25471b861b261a751a6b0b8a0b3705370b760b560b16043b953b785a7b5a6)) = box30597_11_gram66_run96 := by decide +kernel

private def box30597_11_gram66_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram66_run96.bind (run row30597Orientation.signs 23 0x32ba43b9a3b753b771a5a785738543858475a265b4938453b4a25471b261a751a6b0b370a37053703270b760b160))).map Grid.toRows)
private def box30597_11_gram66_run128 : Option (Grid 12) := box30597_11_gram66_run128Rows.map Grid.ofRows
private theorem box30597_11_gram66_run128_eq : (box30597_11_gram66_run96.bind (run row30597Orientation.signs 23 0x32ba43b9a3b753b771a5a785738543858475a265b4938453b4a25471b261a751a6b0b370a37053703270b760b160)) = box30597_11_gram66_run128 := by decide +kernel

private theorem box30597_11_gram66_run : box30597_11_gram64_right.bind (run row30597Orientation.signs 151 0x32ba43b9a3b753b771a5a785738543858475a265b4938453b4a25471b261a751a6b0b370a37053703270b760b16085ba43b953b7b5a671a5a78573854385a675a47584754275a265b493b073b4a2b0a25471b861b261a751a6b0b8a0b3705370b760b560b16043b953b785a7b5a681a571a5a78573854385a6758675a475847542758175a265b073b4a2b1a25471b261a7518051a6b05370b76085a781a571a5a7857385a675a4758175b093b3705370b760b560b16090b785a7a7857385b093b3705370b76073a890b785a7a785b093b370a370b76073a890b785a7a785b093b370a37073a890b785a7a785b093b370a37085ba73a890b7a785b86185a781a781a5a785a32085bab093b861b7613270b560816073a890b780a781a5b093b1a2b0a2a751a451a251a051a621b370) = box30597_11_gram66_run128 :=
  run_from_eq row30597Orientation.signs 32 119 0x32ba43b9a3b753b771a5a785738543858475a265b4938453b4a25471b261a751a6b0b370a37053703270b760b16085ba43b953b7b5a671a5a78573854385a675a47584754275a265b493b073b4a2b0a25471b861b261a751a6b0b8a0b3705370b760b560b16043b953b785a7b5a681a571a5a78573854385a6758675a475847542758175a265b073b4a2b1a25471b261a7518051a6b05370b76085a781a571a5a7857385a675a4758175b093b3705370b760b560b16090b785a7a7857385b093b3705370b76073a890b785a7a785b093b370a370b76073a890b785a7a785b093b370a37073a890b785a7a785b093b370a37085ba73a890b7a785b86185a781a781a5a785a32085bab093b861b7613270b560816073a890b780a781a5b093b1a2b0a2a751a451a251a051a621b370 box30597_11_gram66_run0_eq (run_from_eq row30597Orientation.signs 32 87 0x32ba43b9a3b753b771a5a785738543858475a265b4938453b4a25471b261a751a6b0b370a37053703270b760b16085ba43b953b7b5a671a5a78573854385a675a47584754275a265b493b073b4a2b0a25471b861b261a751a6b0b8a0b3705370b760b560b16043b953b785a7b5a681a571a5a78573854385a6758675a475847542758175a265b073b4a2b1a25471b261a7518051a6b05370b76085a781a571a5a7857385a675a4758175b093b3705370b760b560b16090b785a7a7857385b093b3705370b76073a890b785a7a785b093b370a370b76073a890b785a7a785b093b370a37073a890b785a7a785b093 box30597_11_gram66_run32_eq (run_from_eq row30597Orientation.signs 32 55 0x32ba43b9a3b753b771a5a785738543858475a265b4938453b4a25471b261a751a6b0b370a37053703270b760b16085ba43b953b7b5a671a5a78573854385a675a47584754275a265b493b073b4a2b0a25471b861b261a751a6b0b8a0b3705370b760b560b16043b953b785a7b5a681a571a5a78573854385a6758675a475847542758175a265b073b4a2b1a25471b261a7518051a6b05370b76085a781a571a5a7857385a675a4758175b093b370 box30597_11_gram66_run64_eq (run_from_eq row30597Orientation.signs 32 23 0x32ba43b9a3b753b771a5a785738543858475a265b4938453b4a25471b261a751a6b0b370a37053703270b760b16085ba43b953b7b5a671a5a78573854385a675a47584754275a265b493b073b4a2b0a25471b861b261a751a6b0b8a0b3705370b760b560b16043b953b785a7b5a6 box30597_11_gram66_run96_eq (box30597_11_gram66_run128_eq))))

private def box30597_11_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram66_run128 0 0 1 2 (119972862758333) false).map Grid.toRows)
private def box30597_11_gram66_left : Option (Grid 12) := box30597_11_gram66_leftRows.map Grid.ofRows
private theorem box30597_11_gram66_left_eq : splitChild? row30597Orientation.signs box30597_11_gram66_run128 0 0 1 2 (119972862758333) false = box30597_11_gram66_left := by decide +kernel

private def box30597_11_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram66_run128 0 0 1 2 (119972862758333) true).map Grid.toRows)
private def box30597_11_gram66_right : Option (Grid 12) := box30597_11_gram66_rightRows.map Grid.ofRows
private theorem box30597_11_gram66_right_eq : splitChild? row30597Orientation.signs box30597_11_gram66_run128 0 0 1 2 (119972862758333) true = box30597_11_gram66_right := by decide +kernel

private def box30597_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram66_left.bind (run row30597Orientation.signs 4 0x7143715273413120))).map Grid.toRows)
private def box30597_11_gram67_run0 : Option (Grid 12) := box30597_11_gram67_run0Rows.map Grid.ofRows
private theorem box30597_11_gram67_run0_eq : (box30597_11_gram66_left.bind (run row30597Orientation.signs 4 0x7143715273413120)) = box30597_11_gram67_run0 := by decide +kernel

private theorem box30597_11_gram67_run : box30597_11_gram66_left.bind (run row30597Orientation.signs 4 0x7143715273413120) = box30597_11_gram67_run0 :=
  box30597_11_gram67_run0_eq

def box30597_11_gram67 : Tree 12 := .close 4 0x7143715273413120
private theorem box30597_11_gram67_checked : box30597_11_gram67.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram66_left = true :=
  Tree.checkToFrom_close_eq box30597_11_gram67_run (by decide +kernel)

private def box30597_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram66_right.bind (run row30597Orientation.signs 1 0x8543))).map Grid.toRows)
private def box30597_11_gram68_run0 : Option (Grid 12) := box30597_11_gram68_run0Rows.map Grid.ofRows
private theorem box30597_11_gram68_run0_eq : (box30597_11_gram66_right.bind (run row30597Orientation.signs 1 0x8543)) = box30597_11_gram68_run0 := by decide +kernel

private theorem box30597_11_gram68_run : box30597_11_gram66_right.bind (run row30597Orientation.signs 1 0x8543) = box30597_11_gram68_run0 :=
  box30597_11_gram68_run0_eq

def box30597_11_gram68 : Tree 12 := .close 1 0x8543
private theorem box30597_11_gram68_checked : box30597_11_gram68.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram66_right = true :=
  Tree.checkToFrom_close_eq box30597_11_gram68_run (by decide +kernel)

def box30597_11_gram66 : Tree 12 := .split 151 0x32ba43b9a3b753b771a5a785738543858475a265b4938453b4a25471b261a751a6b0b370a37053703270b760b16085ba43b953b7b5a671a5a78573854385a675a47584754275a265b493b073b4a2b0a25471b861b261a751a6b0b8a0b3705370b760b560b16043b953b785a7b5a681a571a5a78573854385a6758675a475847542758175a265b073b4a2b1a25471b261a7518051a6b05370b76085a781a571a5a7857385a675a4758175b093b3705370b760b560b16090b785a7a7857385b093b3705370b76073a890b785a7a785b093b370a370b76073a890b785a7a785b093b370a37073a890b785a7a785b093b370a37085ba73a890b7a785b86185a781a781a5a785a32085bab093b861b7613270b560816073a890b780a781a5b093b1a2b0a2a751a451a251a051a621b370 1 2 (119972862758333) box30597_11_gram67 box30597_11_gram68
private theorem box30597_11_gram66_checked : box30597_11_gram66.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram64_right = true :=
  Tree.checkToFrom_split_eq box30597_11_gram66_run box30597_11_gram66_left_eq box30597_11_gram66_right_eq box30597_11_gram67_checked box30597_11_gram68_checked

def box30597_11_gram64 : Tree 12 := .split 29 0x90b7b093b370327073a890b79764a320312085ba64755471b861b761a751b5213270816064104075b1a2b0a27152615270526052a251a0515021 1 10 (199712066664191) box30597_11_gram65 box30597_11_gram66
private theorem box30597_11_gram64_checked : box30597_11_gram64.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram63_left = true :=
  Tree.checkToFrom_split_eq box30597_11_gram64_run box30597_11_gram64_left_eq box30597_11_gram64_right_eq box30597_11_gram65_checked box30597_11_gram66_checked

private def box30597_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram63_right.bind (run row30597Orientation.signs 27 0x71a881a5a175857181a5a785817585a7a78585a7a78585bab861816080a7b175b571b761a751b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_11_gram69_run0 : Option (Grid 12) := box30597_11_gram69_run0Rows.map Grid.ofRows
private theorem box30597_11_gram69_run0_eq : (box30597_11_gram63_right.bind (run row30597Orientation.signs 27 0x71a881a5a175857181a5a785817585a7a78585a7a78585bab861816080a7b175b571b761a751b1a27152615270526052a251a0515021)) = box30597_11_gram69_run0 := by decide +kernel

private theorem box30597_11_gram69_run : box30597_11_gram63_right.bind (run row30597Orientation.signs 27 0x71a881a5a175857181a5a785817585a7a78585a7a78585bab861816080a7b175b571b761a751b1a27152615270526052a251a0515021) = box30597_11_gram69_run0 :=
  box30597_11_gram69_run0_eq

def box30597_11_gram69 : Tree 12 := .close 27 0x71a881a5a175857181a5a785817585a7a78585a7a78585bab861816080a7b175b571b761a751b1a27152615270526052a251a0515021
private theorem box30597_11_gram69_checked : box30597_11_gram69.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram63_right = true :=
  Tree.checkToFrom_close_eq box30597_11_gram69_run (by decide +kernel)

def box30597_11_gram63 : Tree 12 := .split 0 0x0 1 2 (127265493931334) box30597_11_gram64 box30597_11_gram69
private theorem box30597_11_gram63_checked : box30597_11_gram63.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram59_right = true :=
  Tree.checkToFrom_split_eq box30597_11_gram63_run box30597_11_gram63_left_eq box30597_11_gram63_right_eq box30597_11_gram64_checked box30597_11_gram69_checked

def box30597_11_gram59 : Tree 12 := .split 2 0x54717152 1 10 (191203019306676) box30597_11_gram60 box30597_11_gram63
private theorem box30597_11_gram59_checked : box30597_11_gram59.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram58_left = true :=
  Tree.checkToFrom_split_eq box30597_11_gram59_run box30597_11_gram59_left_eq box30597_11_gram59_right_eq box30597_11_gram60_checked box30597_11_gram63_checked

private def box30597_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram58_right.bind (run row30597Orientation.signs 8 0xb175b572b162b7616175b1a2b1627152))).map Grid.toRows)
private def box30597_11_gram70_run0 : Option (Grid 12) := box30597_11_gram70_run0Rows.map Grid.ofRows
private theorem box30597_11_gram70_run0_eq : (box30597_11_gram58_right.bind (run row30597Orientation.signs 8 0xb175b572b162b7616175b1a2b1627152)) = box30597_11_gram70_run0 := by decide +kernel

private theorem box30597_11_gram70_run : box30597_11_gram58_right.bind (run row30597Orientation.signs 8 0xb175b572b162b7616175b1a2b1627152) = box30597_11_gram70_run0 :=
  box30597_11_gram70_run0_eq

private def box30597_11_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram70_run0 0 0 1 10 (191203019306676) false).map Grid.toRows)
private def box30597_11_gram70_left : Option (Grid 12) := box30597_11_gram70_leftRows.map Grid.ofRows
private theorem box30597_11_gram70_left_eq : splitChild? row30597Orientation.signs box30597_11_gram70_run0 0 0 1 10 (191203019306676) false = box30597_11_gram70_left := by decide +kernel

private def box30597_11_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram70_run0 0 0 1 10 (191203019306676) true).map Grid.toRows)
private def box30597_11_gram70_right : Option (Grid 12) := box30597_11_gram70_rightRows.map Grid.ofRows
private theorem box30597_11_gram70_right_eq : splitChild? row30597Orientation.signs box30597_11_gram70_run0 0 0 1 10 (191203019306676) true = box30597_11_gram70_right := by decide +kernel

private def box30597_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram70_left.bind (run row30597Orientation.signs 3 0x81a585a7a751))).map Grid.toRows)
private def box30597_11_gram71_run0 : Option (Grid 12) := box30597_11_gram71_run0Rows.map Grid.ofRows
private theorem box30597_11_gram71_run0_eq : (box30597_11_gram70_left.bind (run row30597Orientation.signs 3 0x81a585a7a751)) = box30597_11_gram71_run0 := by decide +kernel

private theorem box30597_11_gram71_run : box30597_11_gram70_left.bind (run row30597Orientation.signs 3 0x81a585a7a751) = box30597_11_gram71_run0 :=
  box30597_11_gram71_run0_eq

private def box30597_11_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram71_run0 0 0 1 2 (156436018623337) false).map Grid.toRows)
private def box30597_11_gram71_left : Option (Grid 12) := box30597_11_gram71_leftRows.map Grid.ofRows
private theorem box30597_11_gram71_left_eq : splitChild? row30597Orientation.signs box30597_11_gram71_run0 0 0 1 2 (156436018623337) false = box30597_11_gram71_left := by decide +kernel

private def box30597_11_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram71_run0 0 0 1 2 (156436018623337) true).map Grid.toRows)
private def box30597_11_gram71_right : Option (Grid 12) := box30597_11_gram71_rightRows.map Grid.ofRows
private theorem box30597_11_gram71_right_eq : splitChild? row30597Orientation.signs box30597_11_gram71_run0 0 0 1 2 (156436018623337) true = box30597_11_gram71_right := by decide +kernel

private def box30597_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram71_left.bind (run row30597Orientation.signs 11 0x75a8857181a7a751816080a7715270526052a0515021))).map Grid.toRows)
private def box30597_11_gram72_run0 : Option (Grid 12) := box30597_11_gram72_run0Rows.map Grid.ofRows
private theorem box30597_11_gram72_run0_eq : (box30597_11_gram71_left.bind (run row30597Orientation.signs 11 0x75a8857181a7a751816080a7715270526052a0515021)) = box30597_11_gram72_run0 := by decide +kernel

private theorem box30597_11_gram72_run : box30597_11_gram71_left.bind (run row30597Orientation.signs 11 0x75a8857181a7a751816080a7715270526052a0515021) = box30597_11_gram72_run0 :=
  box30597_11_gram72_run0_eq

def box30597_11_gram72 : Tree 12 := .close 11 0x75a8857181a7a751816080a7715270526052a0515021
private theorem box30597_11_gram72_checked : box30597_11_gram72.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram71_left = true :=
  Tree.checkToFrom_close_eq box30597_11_gram72_run (by decide +kernel)

private def box30597_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram71_right.bind (run row30597Orientation.signs 11 0xa18781a681a5a67586718571a75181756175a6b27152))).map Grid.toRows)
private def box30597_11_gram73_run0 : Option (Grid 12) := box30597_11_gram73_run0Rows.map Grid.ofRows
private theorem box30597_11_gram73_run0_eq : (box30597_11_gram71_right.bind (run row30597Orientation.signs 11 0xa18781a681a5a67586718571a75181756175a6b27152)) = box30597_11_gram73_run0 := by decide +kernel

private theorem box30597_11_gram73_run : box30597_11_gram71_right.bind (run row30597Orientation.signs 11 0xa18781a681a5a67586718571a75181756175a6b27152) = box30597_11_gram73_run0 :=
  box30597_11_gram73_run0_eq

def box30597_11_gram73 : Tree 12 := .close 11 0xa18781a681a5a67586718571a75181756175a6b27152
private theorem box30597_11_gram73_checked : box30597_11_gram73.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram71_right = true :=
  Tree.checkToFrom_close_eq box30597_11_gram73_run (by decide +kernel)

def box30597_11_gram71 : Tree 12 := .split 3 0x81a585a7a751 1 2 (156436018623337) box30597_11_gram72 box30597_11_gram73
private theorem box30597_11_gram71_checked : box30597_11_gram71.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram70_left = true :=
  Tree.checkToFrom_split_eq box30597_11_gram71_run box30597_11_gram71_left_eq box30597_11_gram71_right_eq box30597_11_gram72_checked box30597_11_gram73_checked

private def box30597_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram70_right.bind (run row30597Orientation.signs 23 0x81a58175857185a781a781a5a785817585bab871b861b761b1a781a5b1758175b571b76185a7b1a7b175b761a751))).map Grid.toRows)
private def box30597_11_gram74_run0 : Option (Grid 12) := box30597_11_gram74_run0Rows.map Grid.ofRows
private theorem box30597_11_gram74_run0_eq : (box30597_11_gram70_right.bind (run row30597Orientation.signs 23 0x81a58175857185a781a781a5a785817585bab871b861b761b1a781a5b1758175b571b76185a7b1a7b175b761a751)) = box30597_11_gram74_run0 := by decide +kernel

private theorem box30597_11_gram74_run : box30597_11_gram70_right.bind (run row30597Orientation.signs 23 0x81a58175857185a781a781a5a785817585bab871b861b761b1a781a5b1758175b571b76185a7b1a7b175b761a751) = box30597_11_gram74_run0 :=
  box30597_11_gram74_run0_eq

def box30597_11_gram74 : Tree 12 := .close 23 0x81a58175857185a781a781a5a785817585bab871b861b761b1a781a5b1758175b571b76185a7b1a7b175b761a751
private theorem box30597_11_gram74_checked : box30597_11_gram74.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram70_right = true :=
  Tree.checkToFrom_close_eq box30597_11_gram74_run (by decide +kernel)

def box30597_11_gram70 : Tree 12 := .split 8 0xb175b572b162b7616175b1a2b1627152 1 10 (191203019306676) box30597_11_gram71 box30597_11_gram74
private theorem box30597_11_gram70_checked : box30597_11_gram70.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram58_right = true :=
  Tree.checkToFrom_split_eq box30597_11_gram70_run box30597_11_gram70_left_eq box30597_11_gram70_right_eq box30597_11_gram71_checked box30597_11_gram74_checked

def box30597_11_gram58 : Tree 12 := .split 0 0x0 1 2 (141850756277336) box30597_11_gram59 box30597_11_gram70
theorem box30597_11_gram58_checked : box30597_11_gram58.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram40_right = true :=
  Tree.checkToFrom_split_eq box30597_11_gram58_run box30597_11_gram58_left_eq box30597_11_gram58_right_eq box30597_11_gram59_checked box30597_11_gram70_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
