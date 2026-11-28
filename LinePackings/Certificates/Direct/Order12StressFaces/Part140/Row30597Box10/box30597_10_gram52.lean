module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box10.Bounds

/-! # Gram checks for row 30597 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30597_10_gram52_run : box30597_10_gram34_right.bind (run row30597Orientation.signs 0 0x0) = box30597_10_gram34_right :=
  run_from_zero row30597Orientation.signs 0 box30597_10_gram34_right

private def box30597_10_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram34_right 0 0 1 2 (142519353524949) false).map Grid.toRows)
private def box30597_10_gram52_left : Option (Grid 12) := box30597_10_gram52_leftRows.map Grid.ofRows
private theorem box30597_10_gram52_left_eq : splitChild? row30597Orientation.signs box30597_10_gram34_right 0 0 1 2 (142519353524949) false = box30597_10_gram52_left := by decide +kernel

private def box30597_10_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram34_right 0 0 1 2 (142519353524949) true).map Grid.toRows)
private def box30597_10_gram52_right : Option (Grid 12) := box30597_10_gram52_rightRows.map Grid.ofRows
private theorem box30597_10_gram52_right_eq : splitChild? row30597Orientation.signs box30597_10_gram34_right 0 0 1 2 (142519353524949) true = box30597_10_gram52_right := by decide +kernel

private def box30597_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram52_left.bind (run row30597Orientation.signs 3 0x5471b0627152))).map Grid.toRows)
private def box30597_10_gram53_run0 : Option (Grid 12) := box30597_10_gram53_run0Rows.map Grid.ofRows
private theorem box30597_10_gram53_run0_eq : (box30597_10_gram52_left.bind (run row30597Orientation.signs 3 0x5471b0627152)) = box30597_10_gram53_run0 := by decide +kernel

private theorem box30597_10_gram53_run : box30597_10_gram52_left.bind (run row30597Orientation.signs 3 0x5471b0627152) = box30597_10_gram53_run0 :=
  box30597_10_gram53_run0_eq

private def box30597_10_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram53_run0 0 0 1 10 (190451065881222) false).map Grid.toRows)
private def box30597_10_gram53_left : Option (Grid 12) := box30597_10_gram53_leftRows.map Grid.ofRows
private theorem box30597_10_gram53_left_eq : splitChild? row30597Orientation.signs box30597_10_gram53_run0 0 0 1 10 (190451065881222) false = box30597_10_gram53_left := by decide +kernel

private def box30597_10_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram53_run0 0 0 1 10 (190451065881222) true).map Grid.toRows)
private def box30597_10_gram53_right : Option (Grid 12) := box30597_10_gram53_rightRows.map Grid.ofRows
private theorem box30597_10_gram53_right_eq : splitChild? row30597Orientation.signs box30597_10_gram53_run0 0 0 1 10 (190451065881222) true = box30597_10_gram53_right := by decide +kernel

private theorem box30597_10_gram54_run : box30597_10_gram53_left.bind (run row30597Orientation.signs 0 0x0) = box30597_10_gram53_left :=
  run_from_zero row30597Orientation.signs 0 box30597_10_gram53_left

private def box30597_10_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram53_left 0 0 1 2 (127671263990189) false).map Grid.toRows)
private def box30597_10_gram54_left : Option (Grid 12) := box30597_10_gram54_leftRows.map Grid.ofRows
private theorem box30597_10_gram54_left_eq : splitChild? row30597Orientation.signs box30597_10_gram53_left 0 0 1 2 (127671263990189) false = box30597_10_gram54_left := by decide +kernel

private def box30597_10_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram53_left 0 0 1 2 (127671263990189) true).map Grid.toRows)
private def box30597_10_gram54_right : Option (Grid 12) := box30597_10_gram54_rightRows.map Grid.ofRows
private theorem box30597_10_gram54_right_eq : splitChild? row30597Orientation.signs box30597_10_gram53_left 0 0 1 2 (127671263990189) true = box30597_10_gram54_right := by decide +kernel

private def box30597_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram54_left.bind (run row30597Orientation.signs 32 0x70a8a765806363b1a6b08670b1603160b093806363b1b3616370316073a890b7b093904363b1b361a370637043b973a8b361a370637073a863716351a370537073a89764b4a2a421a3203120647542754075a4b2b4715471b761b061a751327064104075b1a2a7627152615270526052a251a051a6215021))).map Grid.toRows)
private def box30597_10_gram55_run0 : Option (Grid 12) := box30597_10_gram55_run0Rows.map Grid.ofRows
private theorem box30597_10_gram55_run0_eq : (box30597_10_gram54_left.bind (run row30597Orientation.signs 32 0x70a8a765806363b1a6b08670b1603160b093806363b1b3616370316073a890b7b093904363b1b361a370637043b973a8b361a370637073a863716351a370537073a89764b4a2a421a3203120647542754075a4b2b4715471b761b061a751327064104075b1a2a7627152615270526052a251a051a6215021)) = box30597_10_gram55_run0 := by decide +kernel

private def box30597_10_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram55_run0.bind (run row30597Orientation.signs 28 0x70a8a765806363b1a6b08670b1603160b093806363b1b3616370316073a890b7b093904363b1b361a370637043b973a8b361a370637073a8))).map Grid.toRows)
private def box30597_10_gram55_run32 : Option (Grid 12) := box30597_10_gram55_run32Rows.map Grid.ofRows
private theorem box30597_10_gram55_run32_eq : (box30597_10_gram55_run0.bind (run row30597Orientation.signs 28 0x70a8a765806363b1a6b08670b1603160b093806363b1b3616370316073a890b7b093904363b1b361a370637043b973a8b361a370637073a8)) = box30597_10_gram55_run32 := by decide +kernel

private theorem box30597_10_gram55_run : box30597_10_gram54_left.bind (run row30597Orientation.signs 60 0x70a8a765806363b1a6b08670b1603160b093806363b1b3616370316073a890b7b093904363b1b361a370637043b973a8b361a370637073a863716351a370537073a89764b4a2a421a3203120647542754075a4b2b4715471b761b061a751327064104075b1a2a7627152615270526052a251a051a6215021) = box30597_10_gram55_run32 :=
  run_from_eq row30597Orientation.signs 32 28 0x70a8a765806363b1a6b08670b1603160b093806363b1b3616370316073a890b7b093904363b1b361a370637043b973a8b361a370637073a863716351a370537073a89764b4a2a421a3203120647542754075a4b2b4715471b761b061a751327064104075b1a2a7627152615270526052a251a051a6215021 box30597_10_gram55_run0_eq (box30597_10_gram55_run32_eq)

def box30597_10_gram55 : Tree 12 := .close 60 0x70a8a765806363b1a6b08670b1603160b093806363b1b3616370316073a890b7b093904363b1b361a370637043b973a8b361a370637073a863716351a370537073a89764b4a2a421a3203120647542754075a4b2b4715471b761b061a751327064104075b1a2a7627152615270526052a251a051a6215021
private theorem box30597_10_gram55_checked : box30597_10_gram55.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram54_left = true :=
  Tree.checkToFrom_close_eq box30597_10_gram55_run (by decide +kernel)

private def box30597_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram54_right.bind (run row30597Orientation.signs 32 0x70a8a76580b3b0a2b871b861b7618061a6b0b370b760b16073a881a7a0b6a675b073b370a37073a8a785b083b861b370a37085ba73a88671b861a37073a881a780a781a5a7858175a37085ba73a8b8618160a32080a7b576b761b061a751a6213270b1a2b0a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_10_gram56_run0 : Option (Grid 12) := box30597_10_gram56_run0Rows.map Grid.ofRows
private theorem box30597_10_gram56_run0_eq : (box30597_10_gram54_right.bind (run row30597Orientation.signs 32 0x70a8a76580b3b0a2b871b861b7618061a6b0b370b760b16073a881a7a0b6a675b073b370a37073a8a785b083b861b370a37085ba73a88671b861a37073a881a780a781a5a7858175a37085ba73a8b8618160a32080a7b576b761b061a751a6213270b1a2b0a27152615270526052a251a0515021)) = box30597_10_gram56_run0 := by decide +kernel

private def box30597_10_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram56_run0.bind (run row30597Orientation.signs 26 0x70a8a76580b3b0a2b871b861b7618061a6b0b370b760b16073a881a7a0b6a675b073b370a37073a8a785b083b861b370a37085ba))).map Grid.toRows)
private def box30597_10_gram56_run32 : Option (Grid 12) := box30597_10_gram56_run32Rows.map Grid.ofRows
private theorem box30597_10_gram56_run32_eq : (box30597_10_gram56_run0.bind (run row30597Orientation.signs 26 0x70a8a76580b3b0a2b871b861b7618061a6b0b370b760b16073a881a7a0b6a675b073b370a37073a8a785b083b861b370a37085ba)) = box30597_10_gram56_run32 := by decide +kernel

private theorem box30597_10_gram56_run : box30597_10_gram54_right.bind (run row30597Orientation.signs 58 0x70a8a76580b3b0a2b871b861b7618061a6b0b370b760b16073a881a7a0b6a675b073b370a37073a8a785b083b861b370a37085ba73a88671b861a37073a881a780a781a5a7858175a37085ba73a8b8618160a32080a7b576b761b061a751a6213270b1a2b0a27152615270526052a251a0515021) = box30597_10_gram56_run32 :=
  run_from_eq row30597Orientation.signs 32 26 0x70a8a76580b3b0a2b871b861b7618061a6b0b370b760b16073a881a7a0b6a675b073b370a37073a8a785b083b861b370a37085ba73a88671b861a37073a881a780a781a5a7858175a37085ba73a8b8618160a32080a7b576b761b061a751a6213270b1a2b0a27152615270526052a251a0515021 box30597_10_gram56_run0_eq (box30597_10_gram56_run32_eq)

def box30597_10_gram56 : Tree 12 := .close 58 0x70a8a76580b3b0a2b871b861b7618061a6b0b370b760b16073a881a7a0b6a675b073b370a37073a8a785b083b861b370a37085ba73a88671b861a37073a881a780a781a5a7858175a37085ba73a8b8618160a32080a7b576b761b061a751a6213270b1a2b0a27152615270526052a251a0515021
private theorem box30597_10_gram56_checked : box30597_10_gram56.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram54_right = true :=
  Tree.checkToFrom_close_eq box30597_10_gram56_run (by decide +kernel)

def box30597_10_gram54 : Tree 12 := .split 0 0x0 1 2 (127671263990189) box30597_10_gram55 box30597_10_gram56
private theorem box30597_10_gram54_checked : box30597_10_gram54.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram53_left = true :=
  Tree.checkToFrom_split_eq box30597_10_gram54_run box30597_10_gram54_left_eq box30597_10_gram54_right_eq box30597_10_gram55_checked box30597_10_gram56_checked

private theorem box30597_10_gram57_run : box30597_10_gram53_right.bind (run row30597Orientation.signs 0 0x0) = box30597_10_gram53_right :=
  run_from_zero row30597Orientation.signs 0 box30597_10_gram53_right

private def box30597_10_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram53_right 0 0 1 2 (127671263990189) false).map Grid.toRows)
private def box30597_10_gram57_left : Option (Grid 12) := box30597_10_gram57_leftRows.map Grid.ofRows
private theorem box30597_10_gram57_left_eq : splitChild? row30597Orientation.signs box30597_10_gram53_right 0 0 1 2 (127671263990189) false = box30597_10_gram57_left := by decide +kernel

private def box30597_10_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram53_right 0 0 1 2 (127671263990189) true).map Grid.toRows)
private def box30597_10_gram57_right : Option (Grid 12) := box30597_10_gram57_rightRows.map Grid.ofRows
private theorem box30597_10_gram57_right_eq : splitChild? row30597Orientation.signs box30597_10_gram53_right 0 0 1 2 (127671263990189) true = box30597_10_gram57_right := by decide +kernel

private def box30597_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram57_left.bind (run row30597Orientation.signs 32 0x85bab861b16081a5a7858175b093b1a2b37085ba73a890b7b093b861b261b370a370b760b16073a890b781a5a7858175b093b370a370b76085ba73a890b7a785b093b861b370a370b760b160816085ba73a890b780a781a5a785b093b861b370a370b760b160816085ba73a890b780a7a785b093b861b761b370a370b760b560b16085ba73a890b7b093b861b370a370b560816073a890b780a781a5a7859764b093b370a37085ba73a896b790b79764b8618160a320312080a7b576647542755471b761b061a751327064104075b1a2b0a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_10_gram58_run0 : Option (Grid 12) := box30597_10_gram58_run0Rows.map Grid.ofRows
private theorem box30597_10_gram58_run0_eq : (box30597_10_gram57_left.bind (run row30597Orientation.signs 32 0x85bab861b16081a5a7858175b093b1a2b37085ba73a890b7b093b861b261b370a370b760b16073a890b781a5a7858175b093b370a370b76085ba73a890b7a785b093b861b370a370b760b160816085ba73a890b780a781a5a785b093b861b370a370b760b160816085ba73a890b780a7a785b093b861b761b370a370b760b560b16085ba73a890b7b093b861b370a370b560816073a890b780a781a5a7859764b093b370a37085ba73a896b790b79764b8618160a320312080a7b576647542755471b761b061a751327064104075b1a2b0a27152615270526052a251a0515021)) = box30597_10_gram58_run0 := by decide +kernel

private def box30597_10_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram58_run0.bind (run row30597Orientation.signs 32 0x85bab861b16081a5a7858175b093b1a2b37085ba73a890b7b093b861b261b370a370b760b16073a890b781a5a7858175b093b370a370b76085ba73a890b7a785b093b861b370a370b760b160816085ba73a890b780a781a5a785b093b861b370a370b760b160816085ba73a890b780a7a785b093b861b761b370a370b760b560b16085ba73a890b7b093b861b370a370b560816073a890b780a781a5a7859764))).map Grid.toRows)
private def box30597_10_gram58_run32 : Option (Grid 12) := box30597_10_gram58_run32Rows.map Grid.ofRows
private theorem box30597_10_gram58_run32_eq : (box30597_10_gram58_run0.bind (run row30597Orientation.signs 32 0x85bab861b16081a5a7858175b093b1a2b37085ba73a890b7b093b861b261b370a370b760b16073a890b781a5a7858175b093b370a370b76085ba73a890b7a785b093b861b370a370b760b160816085ba73a890b780a781a5a785b093b861b370a370b760b160816085ba73a890b780a7a785b093b861b761b370a370b760b560b16085ba73a890b7b093b861b370a370b560816073a890b780a781a5a7859764)) = box30597_10_gram58_run32 := by decide +kernel

private def box30597_10_gram58_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram58_run32.bind (run row30597Orientation.signs 32 0x85bab861b16081a5a7858175b093b1a2b37085ba73a890b7b093b861b261b370a370b760b16073a890b781a5a7858175b093b370a370b76085ba73a890b7a785b093b861b370a370b760b160816085ba73a890b780a781a5a785b093b861b370))).map Grid.toRows)
private def box30597_10_gram58_run64 : Option (Grid 12) := box30597_10_gram58_run64Rows.map Grid.ofRows
private theorem box30597_10_gram58_run64_eq : (box30597_10_gram58_run32.bind (run row30597Orientation.signs 32 0x85bab861b16081a5a7858175b093b1a2b37085ba73a890b7b093b861b261b370a370b760b16073a890b781a5a7858175b093b370a370b76085ba73a890b7a785b093b861b370a370b760b160816085ba73a890b780a781a5a785b093b861b370)) = box30597_10_gram58_run64 := by decide +kernel

private def box30597_10_gram58_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram58_run64.bind (run row30597Orientation.signs 16 0x85bab861b16081a5a7858175b093b1a2b37085ba73a890b7b093b861b261b370))).map Grid.toRows)
private def box30597_10_gram58_run96 : Option (Grid 12) := box30597_10_gram58_run96Rows.map Grid.ofRows
private theorem box30597_10_gram58_run96_eq : (box30597_10_gram58_run64.bind (run row30597Orientation.signs 16 0x85bab861b16081a5a7858175b093b1a2b37085ba73a890b7b093b861b261b370)) = box30597_10_gram58_run96 := by decide +kernel

private theorem box30597_10_gram58_run : box30597_10_gram57_left.bind (run row30597Orientation.signs 112 0x85bab861b16081a5a7858175b093b1a2b37085ba73a890b7b093b861b261b370a370b760b16073a890b781a5a7858175b093b370a370b76085ba73a890b7a785b093b861b370a370b760b160816085ba73a890b780a781a5a785b093b861b370a370b760b160816085ba73a890b780a7a785b093b861b761b370a370b760b560b16085ba73a890b7b093b861b370a370b560816073a890b780a781a5a7859764b093b370a37085ba73a896b790b79764b8618160a320312080a7b576647542755471b761b061a751327064104075b1a2b0a27152615270526052a251a0515021) = box30597_10_gram58_run96 :=
  run_from_eq row30597Orientation.signs 32 80 0x85bab861b16081a5a7858175b093b1a2b37085ba73a890b7b093b861b261b370a370b760b16073a890b781a5a7858175b093b370a370b76085ba73a890b7a785b093b861b370a370b760b160816085ba73a890b780a781a5a785b093b861b370a370b760b160816085ba73a890b780a7a785b093b861b761b370a370b760b560b16085ba73a890b7b093b861b370a370b560816073a890b780a781a5a7859764b093b370a37085ba73a896b790b79764b8618160a320312080a7b576647542755471b761b061a751327064104075b1a2b0a27152615270526052a251a0515021 box30597_10_gram58_run0_eq (run_from_eq row30597Orientation.signs 32 48 0x85bab861b16081a5a7858175b093b1a2b37085ba73a890b7b093b861b261b370a370b760b16073a890b781a5a7858175b093b370a370b76085ba73a890b7a785b093b861b370a370b760b160816085ba73a890b780a781a5a785b093b861b370a370b760b160816085ba73a890b780a7a785b093b861b761b370a370b760b560b16085ba73a890b7b093b861b370a370b560816073a890b780a781a5a7859764 box30597_10_gram58_run32_eq (run_from_eq row30597Orientation.signs 32 16 0x85bab861b16081a5a7858175b093b1a2b37085ba73a890b7b093b861b261b370a370b760b16073a890b781a5a7858175b093b370a370b76085ba73a890b7a785b093b861b370a370b760b160816085ba73a890b780a781a5a785b093b861b370 box30597_10_gram58_run64_eq (box30597_10_gram58_run96_eq)))

private def box30597_10_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram58_run96 0 0 1 10 (199151371997998) false).map Grid.toRows)
private def box30597_10_gram58_left : Option (Grid 12) := box30597_10_gram58_leftRows.map Grid.ofRows
private theorem box30597_10_gram58_left_eq : splitChild? row30597Orientation.signs box30597_10_gram58_run96 0 0 1 10 (199151371997998) false = box30597_10_gram58_left := by decide +kernel

private def box30597_10_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram58_run96 0 0 1 10 (199151371997998) true).map Grid.toRows)
private def box30597_10_gram58_right : Option (Grid 12) := box30597_10_gram58_rightRows.map Grid.ofRows
private theorem box30597_10_gram58_right_eq : splitChild? row30597Orientation.signs box30597_10_gram58_run96 0 0 1 10 (199151371997998) true = box30597_10_gram58_right := by decide +kernel

private def box30597_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram58_left.bind (run row30597Orientation.signs 32 0x70a88063a76263b1a6b086706370b1603160312073a880a7a785b0938063b1a2a76263b1a6b0b2a0b370a37063703270b760b160316085ba73a8a785b093b1a263b1b86173b0b2a0b370a37063703170b76073a890b78175b1a2b0a2b261a751a251a051))).map Grid.toRows)
private def box30597_10_gram59_run0 : Option (Grid 12) := box30597_10_gram59_run0Rows.map Grid.ofRows
private theorem box30597_10_gram59_run0_eq : (box30597_10_gram58_left.bind (run row30597Orientation.signs 32 0x70a88063a76263b1a6b086706370b1603160312073a880a7a785b0938063b1a2a76263b1a6b0b2a0b370a37063703270b760b160316085ba73a8a785b093b1a263b1b86173b0b2a0b370a37063703170b76073a890b78175b1a2b0a2b261a751a251a051)) = box30597_10_gram59_run0 := by decide +kernel

private def box30597_10_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram59_run0.bind (run row30597Orientation.signs 18 0x70a88063a76263b1a6b086706370b1603160312073a880a7a785b0938063b1a2a76263b1))).map Grid.toRows)
private def box30597_10_gram59_run32 : Option (Grid 12) := box30597_10_gram59_run32Rows.map Grid.ofRows
private theorem box30597_10_gram59_run32_eq : (box30597_10_gram59_run0.bind (run row30597Orientation.signs 18 0x70a88063a76263b1a6b086706370b1603160312073a880a7a785b0938063b1a2a76263b1)) = box30597_10_gram59_run32 := by decide +kernel

private theorem box30597_10_gram59_run : box30597_10_gram58_left.bind (run row30597Orientation.signs 50 0x70a88063a76263b1a6b086706370b1603160312073a880a7a785b0938063b1a2a76263b1a6b0b2a0b370a37063703270b760b160316085ba73a8a785b093b1a263b1b86173b0b2a0b370a37063703170b76073a890b78175b1a2b0a2b261a751a251a051) = box30597_10_gram59_run32 :=
  run_from_eq row30597Orientation.signs 32 18 0x70a88063a76263b1a6b086706370b1603160312073a880a7a785b0938063b1a2a76263b1a6b0b2a0b370a37063703270b760b160316085ba73a8a785b093b1a263b1b86173b0b2a0b370a37063703170b76073a890b78175b1a2b0a2b261a751a251a051 box30597_10_gram59_run0_eq (box30597_10_gram59_run32_eq)

def box30597_10_gram59 : Tree 12 := .close 50 0x70a88063a76263b1a6b086706370b1603160312073a880a7a785b0938063b1a2a76263b1a6b0b2a0b370a37063703270b760b160316085ba73a8a785b093b1a263b1b86173b0b2a0b370a37063703170b76073a890b78175b1a2b0a2b261a751a251a051
private theorem box30597_10_gram59_checked : box30597_10_gram59.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram58_left = true :=
  Tree.checkToFrom_close_eq box30597_10_gram59_run (by decide +kernel)

private def box30597_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram58_right.bind (run row30597Orientation.signs 32 0x715454838543547143b943a8a3b753b785a7b5a671a5a7857385a67584757354b493b4a2a4715471b261a751a6b0b3705370b760b560b16043b953b785a7b5a671a5a78573854385a6758475a265b073b4a2b1a2b0a2a471b261a6b073b0b3705370b760b560b16073a885a7a785a675b093b1a2b0a2b261b370a370b760b16073a885a7a785b093b370a370b760a32073a890b785a7a785b093b0a2a751a451a251a051a621b370a370))).map Grid.toRows)
private def box30597_10_gram60_run0 : Option (Grid 12) := box30597_10_gram60_run0Rows.map Grid.ofRows
private theorem box30597_10_gram60_run0_eq : (box30597_10_gram58_right.bind (run row30597Orientation.signs 32 0x715454838543547143b943a8a3b753b785a7b5a671a5a7857385a67584757354b493b4a2a4715471b261a751a6b0b3705370b760b560b16043b953b785a7b5a671a5a78573854385a6758475a265b073b4a2b1a2b0a2a471b261a6b073b0b3705370b760b560b16073a885a7a785a675b093b1a2b0a2b261b370a370b760b16073a885a7a785b093b370a370b760a32073a890b785a7a785b093b0a2a751a451a251a051a621b370a370)) = box30597_10_gram60_run0 := by decide +kernel

private def box30597_10_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram60_run0.bind (run row30597Orientation.signs 32 0x715454838543547143b943a8a3b753b785a7b5a671a5a7857385a67584757354b493b4a2a4715471b261a751a6b0b3705370b760b560b16043b953b785a7b5a671a5a78573854385a6758475a265b073b4a2b1a2b0a2a471b261a6b073b0b3705370b760b560b16073a8))).map Grid.toRows)
private def box30597_10_gram60_run32 : Option (Grid 12) := box30597_10_gram60_run32Rows.map Grid.ofRows
private theorem box30597_10_gram60_run32_eq : (box30597_10_gram60_run0.bind (run row30597Orientation.signs 32 0x715454838543547143b943a8a3b753b785a7b5a671a5a7857385a67584757354b493b4a2a4715471b261a751a6b0b3705370b760b560b16043b953b785a7b5a671a5a78573854385a6758475a265b073b4a2b1a2b0a2a471b261a6b073b0b3705370b760b560b16073a8)) = box30597_10_gram60_run32 := by decide +kernel

private def box30597_10_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram60_run32.bind (run row30597Orientation.signs 21 0x715454838543547143b943a8a3b753b785a7b5a671a5a7857385a67584757354b493b4a2a4715471b261))).map Grid.toRows)
private def box30597_10_gram60_run64 : Option (Grid 12) := box30597_10_gram60_run64Rows.map Grid.ofRows
private theorem box30597_10_gram60_run64_eq : (box30597_10_gram60_run32.bind (run row30597Orientation.signs 21 0x715454838543547143b943a8a3b753b785a7b5a671a5a7857385a67584757354b493b4a2a4715471b261)) = box30597_10_gram60_run64 := by decide +kernel

private theorem box30597_10_gram60_run : box30597_10_gram58_right.bind (run row30597Orientation.signs 85 0x715454838543547143b943a8a3b753b785a7b5a671a5a7857385a67584757354b493b4a2a4715471b261a751a6b0b3705370b760b560b16043b953b785a7b5a671a5a78573854385a6758475a265b073b4a2b1a2b0a2a471b261a6b073b0b3705370b760b560b16073a885a7a785a675b093b1a2b0a2b261b370a370b760b16073a885a7a785b093b370a370b760a32073a890b785a7a785b093b0a2a751a451a251a051a621b370a370) = box30597_10_gram60_run64 :=
  run_from_eq row30597Orientation.signs 32 53 0x715454838543547143b943a8a3b753b785a7b5a671a5a7857385a67584757354b493b4a2a4715471b261a751a6b0b3705370b760b560b16043b953b785a7b5a671a5a78573854385a6758475a265b073b4a2b1a2b0a2a471b261a6b073b0b3705370b760b560b16073a885a7a785a675b093b1a2b0a2b261b370a370b760b16073a885a7a785b093b370a370b760a32073a890b785a7a785b093b0a2a751a451a251a051a621b370a370 box30597_10_gram60_run0_eq (run_from_eq row30597Orientation.signs 32 21 0x715454838543547143b943a8a3b753b785a7b5a671a5a7857385a67584757354b493b4a2a4715471b261a751a6b0b3705370b760b560b16043b953b785a7b5a671a5a78573854385a6758475a265b073b4a2b1a2b0a2a471b261a6b073b0b3705370b760b560b16073a8 box30597_10_gram60_run32_eq (box30597_10_gram60_run64_eq))

def box30597_10_gram60 : Tree 12 := .close 85 0x715454838543547143b943a8a3b753b785a7b5a671a5a7857385a67584757354b493b4a2a4715471b261a751a6b0b3705370b760b560b16043b953b785a7b5a671a5a78573854385a6758475a265b073b4a2b1a2b0a2a471b261a6b073b0b3705370b760b560b16073a885a7a785a675b093b1a2b0a2b261b370a370b760b16073a885a7a785b093b370a370b760a32073a890b785a7a785b093b0a2a751a451a251a051a621b370a370
private theorem box30597_10_gram60_checked : box30597_10_gram60.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram58_right = true :=
  Tree.checkToFrom_close_eq box30597_10_gram60_run (by decide +kernel)

def box30597_10_gram58 : Tree 12 := .split 112 0x85bab861b16081a5a7858175b093b1a2b37085ba73a890b7b093b861b261b370a370b760b16073a890b781a5a7858175b093b370a370b76085ba73a890b7a785b093b861b370a370b760b160816085ba73a890b780a781a5a785b093b861b370a370b760b160816085ba73a890b780a7a785b093b861b761b370a370b760b560b16085ba73a890b7b093b861b370a370b560816073a890b780a781a5a7859764b093b370a37085ba73a896b790b79764b8618160a320312080a7b576647542755471b761b061a751327064104075b1a2b0a27152615270526052a251a0515021 1 10 (199151371997998) box30597_10_gram59 box30597_10_gram60
private theorem box30597_10_gram58_checked : box30597_10_gram58.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram57_left = true :=
  Tree.checkToFrom_split_eq box30597_10_gram58_run box30597_10_gram58_left_eq box30597_10_gram58_right_eq box30597_10_gram59_checked box30597_10_gram60_checked

private def box30597_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram57_right.bind (run row30597Orientation.signs 28 0xa1858175857185a781a781a5a785857185a781a781a5a78585bab861816080a7b175b571b761a751b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_10_gram61_run0 : Option (Grid 12) := box30597_10_gram61_run0Rows.map Grid.ofRows
private theorem box30597_10_gram61_run0_eq : (box30597_10_gram57_right.bind (run row30597Orientation.signs 28 0xa1858175857185a781a781a5a785857185a781a781a5a78585bab861816080a7b175b571b761a751b1a27152615270526052a251a0515021)) = box30597_10_gram61_run0 := by decide +kernel

private theorem box30597_10_gram61_run : box30597_10_gram57_right.bind (run row30597Orientation.signs 28 0xa1858175857185a781a781a5a785857185a781a781a5a78585bab861816080a7b175b571b761a751b1a27152615270526052a251a0515021) = box30597_10_gram61_run0 :=
  box30597_10_gram61_run0_eq

def box30597_10_gram61 : Tree 12 := .close 28 0xa1858175857185a781a781a5a785857185a781a781a5a78585bab861816080a7b175b571b761a751b1a27152615270526052a251a0515021
private theorem box30597_10_gram61_checked : box30597_10_gram61.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram57_right = true :=
  Tree.checkToFrom_close_eq box30597_10_gram61_run (by decide +kernel)

def box30597_10_gram57 : Tree 12 := .split 0 0x0 1 2 (127671263990189) box30597_10_gram58 box30597_10_gram61
private theorem box30597_10_gram57_checked : box30597_10_gram57.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram53_right = true :=
  Tree.checkToFrom_split_eq box30597_10_gram57_run box30597_10_gram57_left_eq box30597_10_gram57_right_eq box30597_10_gram58_checked box30597_10_gram61_checked

def box30597_10_gram53 : Tree 12 := .split 3 0x5471b0627152 1 10 (190451065881222) box30597_10_gram54 box30597_10_gram57
private theorem box30597_10_gram53_checked : box30597_10_gram53.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram52_left = true :=
  Tree.checkToFrom_split_eq box30597_10_gram53_run box30597_10_gram53_left_eq box30597_10_gram53_right_eq box30597_10_gram54_checked box30597_10_gram57_checked

private def box30597_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram52_right.bind (run row30597Orientation.signs 4 0x6175b16271526152))).map Grid.toRows)
private def box30597_10_gram62_run0 : Option (Grid 12) := box30597_10_gram62_run0Rows.map Grid.ofRows
private theorem box30597_10_gram62_run0_eq : (box30597_10_gram52_right.bind (run row30597Orientation.signs 4 0x6175b16271526152)) = box30597_10_gram62_run0 := by decide +kernel

private theorem box30597_10_gram62_run : box30597_10_gram52_right.bind (run row30597Orientation.signs 4 0x6175b16271526152) = box30597_10_gram62_run0 :=
  box30597_10_gram62_run0_eq

private def box30597_10_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram62_run0 0 0 1 10 (190451065881222) false).map Grid.toRows)
private def box30597_10_gram62_left : Option (Grid 12) := box30597_10_gram62_leftRows.map Grid.ofRows
private theorem box30597_10_gram62_left_eq : splitChild? row30597Orientation.signs box30597_10_gram62_run0 0 0 1 10 (190451065881222) false = box30597_10_gram62_left := by decide +kernel

private def box30597_10_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram62_run0 0 0 1 10 (190451065881222) true).map Grid.toRows)
private def box30597_10_gram62_right : Option (Grid 12) := box30597_10_gram62_rightRows.map Grid.ofRows
private theorem box30597_10_gram62_right_eq : splitChild? row30597Orientation.signs box30597_10_gram62_run0 0 0 1 10 (190451065881222) true = box30597_10_gram62_right := by decide +kernel

private def box30597_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram62_left.bind (run row30597Orientation.signs 3 0x81a585a7a751))).map Grid.toRows)
private def box30597_10_gram63_run0 : Option (Grid 12) := box30597_10_gram63_run0Rows.map Grid.ofRows
private theorem box30597_10_gram63_run0_eq : (box30597_10_gram62_left.bind (run row30597Orientation.signs 3 0x81a585a7a751)) = box30597_10_gram63_run0 := by decide +kernel

private theorem box30597_10_gram63_run : box30597_10_gram62_left.bind (run row30597Orientation.signs 3 0x81a585a7a751) = box30597_10_gram63_run0 :=
  box30597_10_gram63_run0_eq

private def box30597_10_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram63_run0 0 0 1 2 (157367443059709) false).map Grid.toRows)
private def box30597_10_gram63_left : Option (Grid 12) := box30597_10_gram63_leftRows.map Grid.ofRows
private theorem box30597_10_gram63_left_eq : splitChild? row30597Orientation.signs box30597_10_gram63_run0 0 0 1 2 (157367443059709) false = box30597_10_gram63_left := by decide +kernel

private def box30597_10_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram63_run0 0 0 1 2 (157367443059709) true).map Grid.toRows)
private def box30597_10_gram63_right : Option (Grid 12) := box30597_10_gram63_rightRows.map Grid.ofRows
private theorem box30597_10_gram63_right_eq : splitChild? row30597Orientation.signs box30597_10_gram63_run0 0 0 1 2 (157367443059709) true = box30597_10_gram63_right := by decide +kernel

private def box30597_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram63_left.bind (run row30597Orientation.signs 12 0x71a881a5857181a7a751816080a7715270526052a0515021))).map Grid.toRows)
private def box30597_10_gram64_run0 : Option (Grid 12) := box30597_10_gram64_run0Rows.map Grid.ofRows
private theorem box30597_10_gram64_run0_eq : (box30597_10_gram63_left.bind (run row30597Orientation.signs 12 0x71a881a5857181a7a751816080a7715270526052a0515021)) = box30597_10_gram64_run0 := by decide +kernel

private theorem box30597_10_gram64_run : box30597_10_gram63_left.bind (run row30597Orientation.signs 12 0x71a881a5857181a7a751816080a7715270526052a0515021) = box30597_10_gram64_run0 :=
  box30597_10_gram64_run0_eq

def box30597_10_gram64 : Tree 12 := .close 12 0x71a881a5857181a7a751816080a7715270526052a0515021
private theorem box30597_10_gram64_checked : box30597_10_gram64.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram63_left = true :=
  Tree.checkToFrom_close_eq box30597_10_gram64_run (by decide +kernel)

private def box30597_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram63_right.bind (run row30597Orientation.signs 8 0xa18781a681a5a6758571a75181757152))).map Grid.toRows)
private def box30597_10_gram65_run0 : Option (Grid 12) := box30597_10_gram65_run0Rows.map Grid.ofRows
private theorem box30597_10_gram65_run0_eq : (box30597_10_gram63_right.bind (run row30597Orientation.signs 8 0xa18781a681a5a6758571a75181757152)) = box30597_10_gram65_run0 := by decide +kernel

private theorem box30597_10_gram65_run : box30597_10_gram63_right.bind (run row30597Orientation.signs 8 0xa18781a681a5a6758571a75181757152) = box30597_10_gram65_run0 :=
  box30597_10_gram65_run0_eq

def box30597_10_gram65 : Tree 12 := .close 8 0xa18781a681a5a6758571a75181757152
private theorem box30597_10_gram65_checked : box30597_10_gram65.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram63_right = true :=
  Tree.checkToFrom_close_eq box30597_10_gram65_run (by decide +kernel)

def box30597_10_gram63 : Tree 12 := .split 3 0x81a585a7a751 1 2 (157367443059709) box30597_10_gram64 box30597_10_gram65
private theorem box30597_10_gram63_checked : box30597_10_gram63.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram62_left = true :=
  Tree.checkToFrom_split_eq box30597_10_gram63_run box30597_10_gram63_left_eq box30597_10_gram63_right_eq box30597_10_gram64_checked box30597_10_gram65_checked

private def box30597_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram62_right.bind (run row30597Orientation.signs 18 0xa1858175857185a781a5a785817585bab861b1a781a5b1758175b761b5a785a7b1a2a751))).map Grid.toRows)
private def box30597_10_gram66_run0 : Option (Grid 12) := box30597_10_gram66_run0Rows.map Grid.ofRows
private theorem box30597_10_gram66_run0_eq : (box30597_10_gram62_right.bind (run row30597Orientation.signs 18 0xa1858175857185a781a5a785817585bab861b1a781a5b1758175b761b5a785a7b1a2a751)) = box30597_10_gram66_run0 := by decide +kernel

private theorem box30597_10_gram66_run : box30597_10_gram62_right.bind (run row30597Orientation.signs 18 0xa1858175857185a781a5a785817585bab861b1a781a5b1758175b761b5a785a7b1a2a751) = box30597_10_gram66_run0 :=
  box30597_10_gram66_run0_eq

def box30597_10_gram66 : Tree 12 := .close 18 0xa1858175857185a781a5a785817585bab861b1a781a5b1758175b761b5a785a7b1a2a751
private theorem box30597_10_gram66_checked : box30597_10_gram66.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram62_right = true :=
  Tree.checkToFrom_close_eq box30597_10_gram66_run (by decide +kernel)

def box30597_10_gram62 : Tree 12 := .split 4 0x6175b16271526152 1 10 (190451065881222) box30597_10_gram63 box30597_10_gram66
private theorem box30597_10_gram62_checked : box30597_10_gram62.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram52_right = true :=
  Tree.checkToFrom_split_eq box30597_10_gram62_run box30597_10_gram62_left_eq box30597_10_gram62_right_eq box30597_10_gram63_checked box30597_10_gram66_checked

def box30597_10_gram52 : Tree 12 := .split 0 0x0 1 2 (142519353524949) box30597_10_gram53 box30597_10_gram62
theorem box30597_10_gram52_checked : box30597_10_gram52.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram34_right = true :=
  Tree.checkToFrom_split_eq box30597_10_gram52_run box30597_10_gram52_left_eq box30597_10_gram52_right_eq box30597_10_gram53_checked box30597_10_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
