module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box01.Bounds

/-! # Gram checks for row 21995 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram9_right.bind (run row21995Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box21995_1_gram21_run0 : Option (Grid 12) := box21995_1_gram21_run0Rows.map Grid.ofRows
private theorem box21995_1_gram21_run0_eq : (box21995_1_gram9_right.bind (run row21995Orientation.signs 1 0x98b1)) = box21995_1_gram21_run0 := by decide +kernel

private theorem box21995_1_gram21_run : box21995_1_gram9_right.bind (run row21995Orientation.signs 1 0x98b1) = box21995_1_gram21_run0 :=
  box21995_1_gram21_run0_eq

private def box21995_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram21_run0 0 0 0 5 (182928770499391) false).map Grid.toRows)
private def box21995_1_gram21_left : Option (Grid 12) := box21995_1_gram21_leftRows.map Grid.ofRows
private theorem box21995_1_gram21_left_eq : splitChild? row21995Orientation.signs box21995_1_gram21_run0 0 0 0 5 (182928770499391) false = box21995_1_gram21_left := by decide +kernel

private def box21995_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram21_run0 0 0 0 5 (182928770499391) true).map Grid.toRows)
private def box21995_1_gram21_right : Option (Grid 12) := box21995_1_gram21_rightRows.map Grid.ofRows
private theorem box21995_1_gram21_right_eq : splitChild? row21995Orientation.signs box21995_1_gram21_run0 0 0 0 5 (182928770499391) true = box21995_1_gram21_right := by decide +kernel

private def box21995_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram21_left.bind (run row21995Orientation.signs 30 0x738521537532213032107385215375322130321073852153753221303210738521537532213032102130321073852153753221303210738521505310))).map Grid.toRows)
private def box21995_1_gram22_run0 : Option (Grid 12) := box21995_1_gram22_run0Rows.map Grid.ofRows
private theorem box21995_1_gram22_run0_eq : (box21995_1_gram21_left.bind (run row21995Orientation.signs 30 0x738521537532213032107385215375322130321073852153753221303210738521537532213032102130321073852153753221303210738521505310)) = box21995_1_gram22_run0 := by decide +kernel

private theorem box21995_1_gram22_run : box21995_1_gram21_left.bind (run row21995Orientation.signs 30 0x738521537532213032107385215375322130321073852153753221303210738521537532213032102130321073852153753221303210738521505310) = box21995_1_gram22_run0 :=
  box21995_1_gram22_run0_eq

private def box21995_1_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram22_run0 0 0 1 11 (97738368295837) false).map Grid.toRows)
private def box21995_1_gram22_left : Option (Grid 12) := box21995_1_gram22_leftRows.map Grid.ofRows
private theorem box21995_1_gram22_left_eq : splitChild? row21995Orientation.signs box21995_1_gram22_run0 0 0 1 11 (97738368295837) false = box21995_1_gram22_left := by decide +kernel

private def box21995_1_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram22_run0 0 0 1 11 (97738368295837) true).map Grid.toRows)
private def box21995_1_gram22_right : Option (Grid 12) := box21995_1_gram22_rightRows.map Grid.ofRows
private theorem box21995_1_gram22_right_eq : splitChild? row21995Orientation.signs box21995_1_gram22_run0 0 0 1 11 (97738368295837) true = box21995_1_gram22_right := by decide +kernel

private def box21995_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram22_left.bind (run row21995Orientation.signs 32 0xa174a164a6b174b1b7a1b4a1b751b490946074ba71baa1b8a187a1b471b46184a854b7548672a5b154b15481b45184517451405176b0b490946074baa5878475a1b471b4b7a4a854a5b154b15481845174514051b490946074ba8475a1b454b154814051b490946074ba847554b154814051b490946074ba847554b154814051b490946074ba847554b154814051b490946074ba84a754b1a89154814051b490946074ba84a7a1b474b154b1a891b7814051b490946074ba84b67185a1b4b7a4753286b154b1b78174514051b460745074ba86b973857185715370537532703254b1b78191b061b0b690b490b4607385718582537532b0513210))).map Grid.toRows)
private def box21995_1_gram23_run0 : Option (Grid 12) := box21995_1_gram23_run0Rows.map Grid.ofRows
private theorem box21995_1_gram23_run0_eq : (box21995_1_gram22_left.bind (run row21995Orientation.signs 32 0xa174a164a6b174b1b7a1b4a1b751b490946074ba71baa1b8a187a1b471b46184a854b7548672a5b154b15481b45184517451405176b0b490946074baa5878475a1b471b4b7a4a854a5b154b15481845174514051b490946074ba8475a1b454b154814051b490946074ba847554b154814051b490946074ba847554b154814051b490946074ba847554b154814051b490946074ba84a754b1a89154814051b490946074ba84a7a1b474b154b1a891b7814051b490946074ba84b67185a1b4b7a4753286b154b1b78174514051b460745074ba86b973857185715370537532703254b1b78191b061b0b690b490b4607385718582537532b0513210)) = box21995_1_gram23_run0 := by decide +kernel

private def box21995_1_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram23_run0.bind (run row21995Orientation.signs 32 0xa174a164a6b174b1b7a1b4a1b751b490946074ba71baa1b8a187a1b471b46184a854b7548672a5b154b15481b45184517451405176b0b490946074baa5878475a1b471b4b7a4a854a5b154b15481845174514051b490946074ba8475a1b454b154814051b490946074ba847554b154814051b490946074ba847554b154814051b490946074ba847554b154814051b490946074ba84a754b1a89154814051b490946074ba84a7a1b474b154b1a891b7814051b490946074ba84b6))).map Grid.toRows)
private def box21995_1_gram23_run32 : Option (Grid 12) := box21995_1_gram23_run32Rows.map Grid.ofRows
private theorem box21995_1_gram23_run32_eq : (box21995_1_gram23_run0.bind (run row21995Orientation.signs 32 0xa174a164a6b174b1b7a1b4a1b751b490946074ba71baa1b8a187a1b471b46184a854b7548672a5b154b15481b45184517451405176b0b490946074baa5878475a1b471b4b7a4a854a5b154b15481845174514051b490946074ba8475a1b454b154814051b490946074ba847554b154814051b490946074ba847554b154814051b490946074ba847554b154814051b490946074ba84a754b1a89154814051b490946074ba84a7a1b474b154b1a891b7814051b490946074ba84b6)) = box21995_1_gram23_run32 := by decide +kernel

private def box21995_1_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram23_run32.bind (run row21995Orientation.signs 32 0xa174a164a6b174b1b7a1b4a1b751b490946074ba71baa1b8a187a1b471b46184a854b7548672a5b154b15481b45184517451405176b0b490946074baa5878475a1b471b4b7a4a854a5b154b15481845174514051b490946074ba8475a1b454b154814051b490946074ba847554b154814051b490946074ba8475))).map Grid.toRows)
private def box21995_1_gram23_run64 : Option (Grid 12) := box21995_1_gram23_run64Rows.map Grid.ofRows
private theorem box21995_1_gram23_run64_eq : (box21995_1_gram23_run32.bind (run row21995Orientation.signs 32 0xa174a164a6b174b1b7a1b4a1b751b490946074ba71baa1b8a187a1b471b46184a854b7548672a5b154b15481b45184517451405176b0b490946074baa5878475a1b471b4b7a4a854a5b154b15481845174514051b490946074ba8475a1b454b154814051b490946074ba847554b154814051b490946074ba8475)) = box21995_1_gram23_run64 := by decide +kernel

private def box21995_1_gram23_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram23_run64.bind (run row21995Orientation.signs 29 0xa174a164a6b174b1b7a1b4a1b751b490946074ba71baa1b8a187a1b471b46184a854b7548672a5b154b15481b45184517451405176b0b4909460))).map Grid.toRows)
private def box21995_1_gram23_run96 : Option (Grid 12) := box21995_1_gram23_run96Rows.map Grid.ofRows
private theorem box21995_1_gram23_run96_eq : (box21995_1_gram23_run64.bind (run row21995Orientation.signs 29 0xa174a164a6b174b1b7a1b4a1b751b490946074ba71baa1b8a187a1b471b46184a854b7548672a5b154b15481b45184517451405176b0b4909460)) = box21995_1_gram23_run96 := by decide +kernel

private theorem box21995_1_gram23_run : box21995_1_gram22_left.bind (run row21995Orientation.signs 125 0xa174a164a6b174b1b7a1b4a1b751b490946074ba71baa1b8a187a1b471b46184a854b7548672a5b154b15481b45184517451405176b0b490946074baa5878475a1b471b4b7a4a854a5b154b15481845174514051b490946074ba8475a1b454b154814051b490946074ba847554b154814051b490946074ba847554b154814051b490946074ba847554b154814051b490946074ba84a754b1a89154814051b490946074ba84a7a1b474b154b1a891b7814051b490946074ba84b67185a1b4b7a4753286b154b1b78174514051b460745074ba86b973857185715370537532703254b1b78191b061b0b690b490b4607385718582537532b0513210) = box21995_1_gram23_run96 :=
  run_from_eq row21995Orientation.signs 32 93 0xa174a164a6b174b1b7a1b4a1b751b490946074ba71baa1b8a187a1b471b46184a854b7548672a5b154b15481b45184517451405176b0b490946074baa5878475a1b471b4b7a4a854a5b154b15481845174514051b490946074ba8475a1b454b154814051b490946074ba847554b154814051b490946074ba847554b154814051b490946074ba847554b154814051b490946074ba84a754b1a89154814051b490946074ba84a7a1b474b154b1a891b7814051b490946074ba84b67185a1b4b7a4753286b154b1b78174514051b460745074ba86b973857185715370537532703254b1b78191b061b0b690b490b4607385718582537532b0513210 box21995_1_gram23_run0_eq (run_from_eq row21995Orientation.signs 32 61 0xa174a164a6b174b1b7a1b4a1b751b490946074ba71baa1b8a187a1b471b46184a854b7548672a5b154b15481b45184517451405176b0b490946074baa5878475a1b471b4b7a4a854a5b154b15481845174514051b490946074ba8475a1b454b154814051b490946074ba847554b154814051b490946074ba847554b154814051b490946074ba847554b154814051b490946074ba84a754b1a89154814051b490946074ba84a7a1b474b154b1a891b7814051b490946074ba84b6 box21995_1_gram23_run32_eq (run_from_eq row21995Orientation.signs 32 29 0xa174a164a6b174b1b7a1b4a1b751b490946074ba71baa1b8a187a1b471b46184a854b7548672a5b154b15481b45184517451405176b0b490946074baa5878475a1b471b4b7a4a854a5b154b15481845174514051b490946074ba8475a1b454b154814051b490946074ba847554b154814051b490946074ba8475 box21995_1_gram23_run64_eq (box21995_1_gram23_run96_eq)))

def box21995_1_gram23 : Tree 12 := .close 125 0xa174a164a6b174b1b7a1b4a1b751b490946074ba71baa1b8a187a1b471b46184a854b7548672a5b154b15481b45184517451405176b0b490946074baa5878475a1b471b4b7a4a854a5b154b15481845174514051b490946074ba8475a1b454b154814051b490946074ba847554b154814051b490946074ba847554b154814051b490946074ba847554b154814051b490946074ba84a754b1a89154814051b490946074ba84a7a1b474b154b1a891b7814051b490946074ba84b67185a1b4b7a4753286b154b1b78174514051b460745074ba86b973857185715370537532703254b1b78191b061b0b690b490b4607385718582537532b0513210
private theorem box21995_1_gram23_checked : box21995_1_gram23.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram22_left = true :=
  Tree.checkToFrom_close_eq box21995_1_gram23_run (by decide +kernel)

private def box21995_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram22_right.bind (run row21995Orientation.signs 9 0x437574ba54b1b460b690b732b351b251b051))).map Grid.toRows)
private def box21995_1_gram24_run0 : Option (Grid 12) := box21995_1_gram24_run0Rows.map Grid.ofRows
private theorem box21995_1_gram24_run0_eq : (box21995_1_gram22_right.bind (run row21995Orientation.signs 9 0x437574ba54b1b460b690b732b351b251b051)) = box21995_1_gram24_run0 := by decide +kernel

private theorem box21995_1_gram24_run : box21995_1_gram22_right.bind (run row21995Orientation.signs 9 0x437574ba54b1b460b690b732b351b251b051) = box21995_1_gram24_run0 :=
  box21995_1_gram24_run0_eq

private def box21995_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram24_run0 0 0 0 5 (172129778272897) false).map Grid.toRows)
private def box21995_1_gram24_left : Option (Grid 12) := box21995_1_gram24_leftRows.map Grid.ofRows
private theorem box21995_1_gram24_left_eq : splitChild? row21995Orientation.signs box21995_1_gram24_run0 0 0 0 5 (172129778272897) false = box21995_1_gram24_left := by decide +kernel

private def box21995_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram24_run0 0 0 0 5 (172129778272897) true).map Grid.toRows)
private def box21995_1_gram24_right : Option (Grid 12) := box21995_1_gram24_rightRows.map Grid.ofRows
private theorem box21995_1_gram24_right_eq : splitChild? row21995Orientation.signs box21995_1_gram24_run0 0 0 0 5 (172129778272897) true = box21995_1_gram24_right := by decide +kernel

private def box21995_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram24_left.bind (run row21995Orientation.signs 11 0x7541547074ba71537053b7327032b351b25121505310))).map Grid.toRows)
private def box21995_1_gram25_run0 : Option (Grid 12) := box21995_1_gram25_run0Rows.map Grid.ofRows
private theorem box21995_1_gram25_run0_eq : (box21995_1_gram24_left.bind (run row21995Orientation.signs 11 0x7541547074ba71537053b7327032b351b25121505310)) = box21995_1_gram25_run0 := by decide +kernel

private theorem box21995_1_gram25_run : box21995_1_gram24_left.bind (run row21995Orientation.signs 11 0x7541547074ba71537053b7327032b351b25121505310) = box21995_1_gram25_run0 :=
  box21995_1_gram25_run0_eq

def box21995_1_gram25 : Tree 12 := .close 11 0x7541547074ba71537053b7327032b351b25121505310
private theorem box21995_1_gram25_checked : box21995_1_gram25.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram24_left = true :=
  Tree.checkToFrom_close_eq box21995_1_gram25_run (by decide +kernel)

private def box21995_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram24_right.bind (run row21995Orientation.signs 23 0x71434372735271527451435175415431423174ba7385437574537153b732713242b1b351b2515431325021505310))).map Grid.toRows)
private def box21995_1_gram26_run0 : Option (Grid 12) := box21995_1_gram26_run0Rows.map Grid.ofRows
private theorem box21995_1_gram26_run0_eq : (box21995_1_gram24_right.bind (run row21995Orientation.signs 23 0x71434372735271527451435175415431423174ba7385437574537153b732713242b1b351b2515431325021505310)) = box21995_1_gram26_run0 := by decide +kernel

private theorem box21995_1_gram26_run : box21995_1_gram24_right.bind (run row21995Orientation.signs 23 0x71434372735271527451435175415431423174ba7385437574537153b732713242b1b351b2515431325021505310) = box21995_1_gram26_run0 :=
  box21995_1_gram26_run0_eq

def box21995_1_gram26 : Tree 12 := .close 23 0x71434372735271527451435175415431423174ba7385437574537153b732713242b1b351b2515431325021505310
private theorem box21995_1_gram26_checked : box21995_1_gram26.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram24_right = true :=
  Tree.checkToFrom_close_eq box21995_1_gram26_run (by decide +kernel)

def box21995_1_gram24 : Tree 12 := .split 9 0x437574ba54b1b460b690b732b351b251b051 0 5 (172129778272897) box21995_1_gram25 box21995_1_gram26
private theorem box21995_1_gram24_checked : box21995_1_gram24.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram22_right = true :=
  Tree.checkToFrom_split_eq box21995_1_gram24_run box21995_1_gram24_left_eq box21995_1_gram24_right_eq box21995_1_gram25_checked box21995_1_gram26_checked

def box21995_1_gram22 : Tree 12 := .split 30 0x738521537532213032107385215375322130321073852153753221303210738521537532213032102130321073852153753221303210738521505310 1 11 (97738368295837) box21995_1_gram23 box21995_1_gram24
private theorem box21995_1_gram22_checked : box21995_1_gram22.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram21_left = true :=
  Tree.checkToFrom_split_eq box21995_1_gram22_run box21995_1_gram22_left_eq box21995_1_gram22_right_eq box21995_1_gram23_checked box21995_1_gram24_checked

private def box21995_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram21_right.bind (run row21995Orientation.signs 10 0x7385753232107385215375323210215321505310))).map Grid.toRows)
private def box21995_1_gram27_run0 : Option (Grid 12) := box21995_1_gram27_run0Rows.map Grid.ofRows
private theorem box21995_1_gram27_run0_eq : (box21995_1_gram21_right.bind (run row21995Orientation.signs 10 0x7385753232107385215375323210215321505310)) = box21995_1_gram27_run0 := by decide +kernel

private theorem box21995_1_gram27_run : box21995_1_gram21_right.bind (run row21995Orientation.signs 10 0x7385753232107385215375323210215321505310) = box21995_1_gram27_run0 :=
  box21995_1_gram27_run0_eq

private def box21995_1_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram27_run0 0 0 1 11 (97738368295837) false).map Grid.toRows)
private def box21995_1_gram27_left : Option (Grid 12) := box21995_1_gram27_leftRows.map Grid.ofRows
private theorem box21995_1_gram27_left_eq : splitChild? row21995Orientation.signs box21995_1_gram27_run0 0 0 1 11 (97738368295837) false = box21995_1_gram27_left := by decide +kernel

private def box21995_1_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram27_run0 0 0 1 11 (97738368295837) true).map Grid.toRows)
private def box21995_1_gram27_right : Option (Grid 12) := box21995_1_gram27_rightRows.map Grid.ofRows
private theorem box21995_1_gram27_right_eq : splitChild? row21995Orientation.signs box21995_1_gram27_run0 0 0 1 11 (97738368295837) true = box21995_1_gram27_right := by decide +kernel

private def box21995_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram27_left.bind (run row21995Orientation.signs 10 0x738575327385753273857532b69073857532b051))).map Grid.toRows)
private def box21995_1_gram28_run0 : Option (Grid 12) := box21995_1_gram28_run0Rows.map Grid.ofRows
private theorem box21995_1_gram28_run0_eq : (box21995_1_gram27_left.bind (run row21995Orientation.signs 10 0x738575327385753273857532b69073857532b051)) = box21995_1_gram28_run0 := by decide +kernel

private theorem box21995_1_gram28_run : box21995_1_gram27_left.bind (run row21995Orientation.signs 10 0x738575327385753273857532b69073857532b051) = box21995_1_gram28_run0 :=
  box21995_1_gram28_run0_eq

private def box21995_1_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram28_run0 0 0 0 5 (193727762725885) false).map Grid.toRows)
private def box21995_1_gram28_left : Option (Grid 12) := box21995_1_gram28_leftRows.map Grid.ofRows
private theorem box21995_1_gram28_left_eq : splitChild? row21995Orientation.signs box21995_1_gram28_run0 0 0 0 5 (193727762725885) false = box21995_1_gram28_left := by decide +kernel

private def box21995_1_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram28_run0 0 0 0 5 (193727762725885) true).map Grid.toRows)
private def box21995_1_gram28_right : Option (Grid 12) := box21995_1_gram28_rightRows.map Grid.ofRows
private theorem box21995_1_gram28_right_eq : splitChild? row21995Orientation.signs box21995_1_gram28_run0 0 0 0 5 (193727762725885) true = box21995_1_gram28_right := by decide +kernel

private def box21995_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram28_left.bind (run row21995Orientation.signs 32 0x41a7a18771b5a1b471b4b7a4a854845374534372753274b1b45143515431423173858475437575327132548174ba84a774b1a891b781745174ba84b67385a1b4b7327532713286b1a5b154b142b1749143b0b46086b97385a1b497837153a8b297627652753265b192b091b061b0b690b490b4603210738598b37532b351b251b051325021505310))).map Grid.toRows)
private def box21995_1_gram29_run0 : Option (Grid 12) := box21995_1_gram29_run0Rows.map Grid.ofRows
private theorem box21995_1_gram29_run0_eq : (box21995_1_gram28_left.bind (run row21995Orientation.signs 32 0x41a7a18771b5a1b471b4b7a4a854845374534372753274b1b45143515431423173858475437575327132548174ba84a774b1a891b781745174ba84b67385a1b4b7327532713286b1a5b154b142b1749143b0b46086b97385a1b497837153a8b297627652753265b192b091b061b0b690b490b4603210738598b37532b351b251b051325021505310)) = box21995_1_gram29_run0 := by decide +kernel

private def box21995_1_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram29_run0.bind (run row21995Orientation.signs 32 0x41a7a18771b5a1b471b4b7a4a854845374534372753274b1b45143515431423173858475437575327132548174ba84a774b1a891b781745174ba84b67385a1b4b7327532713286b1))).map Grid.toRows)
private def box21995_1_gram29_run32 : Option (Grid 12) := box21995_1_gram29_run32Rows.map Grid.ofRows
private theorem box21995_1_gram29_run32_eq : (box21995_1_gram29_run0.bind (run row21995Orientation.signs 32 0x41a7a18771b5a1b471b4b7a4a854845374534372753274b1b45143515431423173858475437575327132548174ba84a774b1a891b781745174ba84b67385a1b4b7327532713286b1)) = box21995_1_gram29_run32 := by decide +kernel

private def box21995_1_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram29_run32.bind (run row21995Orientation.signs 4 0x41a7a18771b5a1b4))).map Grid.toRows)
private def box21995_1_gram29_run64 : Option (Grid 12) := box21995_1_gram29_run64Rows.map Grid.ofRows
private theorem box21995_1_gram29_run64_eq : (box21995_1_gram29_run32.bind (run row21995Orientation.signs 4 0x41a7a18771b5a1b4)) = box21995_1_gram29_run64 := by decide +kernel

private theorem box21995_1_gram29_run : box21995_1_gram28_left.bind (run row21995Orientation.signs 68 0x41a7a18771b5a1b471b4b7a4a854845374534372753274b1b45143515431423173858475437575327132548174ba84a774b1a891b781745174ba84b67385a1b4b7327532713286b1a5b154b142b1749143b0b46086b97385a1b497837153a8b297627652753265b192b091b061b0b690b490b4603210738598b37532b351b251b051325021505310) = box21995_1_gram29_run64 :=
  run_from_eq row21995Orientation.signs 32 36 0x41a7a18771b5a1b471b4b7a4a854845374534372753274b1b45143515431423173858475437575327132548174ba84a774b1a891b781745174ba84b67385a1b4b7327532713286b1a5b154b142b1749143b0b46086b97385a1b497837153a8b297627652753265b192b091b061b0b690b490b4603210738598b37532b351b251b051325021505310 box21995_1_gram29_run0_eq (run_from_eq row21995Orientation.signs 32 4 0x41a7a18771b5a1b471b4b7a4a854845374534372753274b1b45143515431423173858475437575327132548174ba84a774b1a891b781745174ba84b67385a1b4b7327532713286b1 box21995_1_gram29_run32_eq (box21995_1_gram29_run64_eq))

def box21995_1_gram29 : Tree 12 := .close 68 0x41a7a18771b5a1b471b4b7a4a854845374534372753274b1b45143515431423173858475437575327132548174ba84a774b1a891b781745174ba84b67385a1b4b7327532713286b1a5b154b142b1749143b0b46086b97385a1b497837153a8b297627652753265b192b091b061b0b690b490b4603210738598b37532b351b251b051325021505310
private theorem box21995_1_gram29_checked : box21995_1_gram29.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram28_left = true :=
  Tree.checkToFrom_close_eq box21995_1_gram29_run (by decide +kernel)

private def box21995_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram28_right.bind (run row21995Orientation.signs 32 0x41b5b475b7a474535471b451543174ba437571b4b7a47453437275327132b7815481b451745154314231321074ba84a77385437571647453765275327132b7815481435174ba84a77385437574532153a8b243727532713254b142b1b7815481b251b460321074ba84a77385849374532153a8b27532713265b1b7814351b25161b0b690321074ba73859083825321537532713254b1b78143b0b4603210738598b3215380537532713280b1b351b051325021505310))).map Grid.toRows)
private def box21995_1_gram30_run0 : Option (Grid 12) := box21995_1_gram30_run0Rows.map Grid.ofRows
private theorem box21995_1_gram30_run0_eq : (box21995_1_gram28_right.bind (run row21995Orientation.signs 32 0x41b5b475b7a474535471b451543174ba437571b4b7a47453437275327132b7815481b451745154314231321074ba84a77385437571647453765275327132b7815481435174ba84a77385437574532153a8b243727532713254b142b1b7815481b251b460321074ba84a77385849374532153a8b27532713265b1b7814351b25161b0b690321074ba73859083825321537532713254b1b78143b0b4603210738598b3215380537532713280b1b351b051325021505310)) = box21995_1_gram30_run0 := by decide +kernel

private def box21995_1_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram30_run0.bind (run row21995Orientation.signs 32 0x41b5b475b7a474535471b451543174ba437571b4b7a47453437275327132b7815481b451745154314231321074ba84a77385437571647453765275327132b7815481435174ba84a77385437574532153a8b243727532713254b142b1b7815481b251b460321074ba84a77385849374532153a8b27532))).map Grid.toRows)
private def box21995_1_gram30_run32 : Option (Grid 12) := box21995_1_gram30_run32Rows.map Grid.ofRows
private theorem box21995_1_gram30_run32_eq : (box21995_1_gram30_run0.bind (run row21995Orientation.signs 32 0x41b5b475b7a474535471b451543174ba437571b4b7a47453437275327132b7815481b451745154314231321074ba84a77385437571647453765275327132b7815481435174ba84a77385437574532153a8b243727532713254b142b1b7815481b251b460321074ba84a77385849374532153a8b27532)) = box21995_1_gram30_run32 := by decide +kernel

private def box21995_1_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram30_run32.bind (run row21995Orientation.signs 27 0x41b5b475b7a474535471b451543174ba437571b4b7a47453437275327132b7815481b451745154314231321074ba84a7738543757164))).map Grid.toRows)
private def box21995_1_gram30_run64 : Option (Grid 12) := box21995_1_gram30_run64Rows.map Grid.ofRows
private theorem box21995_1_gram30_run64_eq : (box21995_1_gram30_run32.bind (run row21995Orientation.signs 27 0x41b5b475b7a474535471b451543174ba437571b4b7a47453437275327132b7815481b451745154314231321074ba84a7738543757164)) = box21995_1_gram30_run64 := by decide +kernel

private theorem box21995_1_gram30_run : box21995_1_gram28_right.bind (run row21995Orientation.signs 91 0x41b5b475b7a474535471b451543174ba437571b4b7a47453437275327132b7815481b451745154314231321074ba84a77385437571647453765275327132b7815481435174ba84a77385437574532153a8b243727532713254b142b1b7815481b251b460321074ba84a77385849374532153a8b27532713265b1b7814351b25161b0b690321074ba73859083825321537532713254b1b78143b0b4603210738598b3215380537532713280b1b351b051325021505310) = box21995_1_gram30_run64 :=
  run_from_eq row21995Orientation.signs 32 59 0x41b5b475b7a474535471b451543174ba437571b4b7a47453437275327132b7815481b451745154314231321074ba84a77385437571647453765275327132b7815481435174ba84a77385437574532153a8b243727532713254b142b1b7815481b251b460321074ba84a77385849374532153a8b27532713265b1b7814351b25161b0b690321074ba73859083825321537532713254b1b78143b0b4603210738598b3215380537532713280b1b351b051325021505310 box21995_1_gram30_run0_eq (run_from_eq row21995Orientation.signs 32 27 0x41b5b475b7a474535471b451543174ba437571b4b7a47453437275327132b7815481b451745154314231321074ba84a77385437571647453765275327132b7815481435174ba84a77385437574532153a8b243727532713254b142b1b7815481b251b460321074ba84a77385849374532153a8b27532 box21995_1_gram30_run32_eq (box21995_1_gram30_run64_eq))

def box21995_1_gram30 : Tree 12 := .close 91 0x41b5b475b7a474535471b451543174ba437571b4b7a47453437275327132b7815481b451745154314231321074ba84a77385437571647453765275327132b7815481435174ba84a77385437574532153a8b243727532713254b142b1b7815481b251b460321074ba84a77385849374532153a8b27532713265b1b7814351b25161b0b690321074ba73859083825321537532713254b1b78143b0b4603210738598b3215380537532713280b1b351b051325021505310
private theorem box21995_1_gram30_checked : box21995_1_gram30.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram28_right = true :=
  Tree.checkToFrom_close_eq box21995_1_gram30_run (by decide +kernel)

def box21995_1_gram28 : Tree 12 := .split 10 0x738575327385753273857532b69073857532b051 0 5 (193727762725885) box21995_1_gram29 box21995_1_gram30
private theorem box21995_1_gram28_checked : box21995_1_gram28.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram27_left = true :=
  Tree.checkToFrom_split_eq box21995_1_gram28_run box21995_1_gram28_left_eq box21995_1_gram28_right_eq box21995_1_gram29_checked box21995_1_gram30_checked

private def box21995_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram27_right.bind (run row21995Orientation.signs 10 0x738575327385753254b1b46073857532b690b051))).map Grid.toRows)
private def box21995_1_gram31_run0 : Option (Grid 12) := box21995_1_gram31_run0Rows.map Grid.ofRows
private theorem box21995_1_gram31_run0_eq : (box21995_1_gram27_right.bind (run row21995Orientation.signs 10 0x738575327385753254b1b46073857532b690b051)) = box21995_1_gram31_run0 := by decide +kernel

private theorem box21995_1_gram31_run : box21995_1_gram27_right.bind (run row21995Orientation.signs 10 0x738575327385753254b1b46073857532b690b051) = box21995_1_gram31_run0 :=
  box21995_1_gram31_run0_eq

private def box21995_1_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram31_run0 0 0 0 5 (193727762725885) false).map Grid.toRows)
private def box21995_1_gram31_left : Option (Grid 12) := box21995_1_gram31_leftRows.map Grid.ofRows
private theorem box21995_1_gram31_left_eq : splitChild? row21995Orientation.signs box21995_1_gram31_run0 0 0 0 5 (193727762725885) false = box21995_1_gram31_left := by decide +kernel

private def box21995_1_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram31_run0 0 0 0 5 (193727762725885) true).map Grid.toRows)
private def box21995_1_gram31_right : Option (Grid 12) := box21995_1_gram31_rightRows.map Grid.ofRows
private theorem box21995_1_gram31_right_eq : splitChild? row21995Orientation.signs box21995_1_gram31_run0 0 0 0 5 (193727762725885) true = box21995_1_gram31_right := by decide +kernel

private def box21995_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram31_left.bind (run row21995Orientation.signs 32 0x41b5b475b17571b4b7a4547374534372753242b174915471b4514351b7415431423197b0b46074ba738543759783745371537053b7327532713254b191b0b690b490b460321074ba7385b7327532b3514351b251b051325021505310))).map Grid.toRows)
private def box21995_1_gram32_run0 : Option (Grid 12) := box21995_1_gram32_run0Rows.map Grid.ofRows
private theorem box21995_1_gram32_run0_eq : (box21995_1_gram31_left.bind (run row21995Orientation.signs 32 0x41b5b475b17571b4b7a4547374534372753242b174915471b4514351b7415431423197b0b46074ba738543759783745371537053b7327532713254b191b0b690b490b460321074ba7385b7327532b3514351b251b051325021505310)) = box21995_1_gram32_run0 := by decide +kernel

private def box21995_1_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram32_run0.bind (run row21995Orientation.signs 14 0x41b5b475b17571b4b7a4547374534372753242b174915471b4514351))).map Grid.toRows)
private def box21995_1_gram32_run32 : Option (Grid 12) := box21995_1_gram32_run32Rows.map Grid.ofRows
private theorem box21995_1_gram32_run32_eq : (box21995_1_gram32_run0.bind (run row21995Orientation.signs 14 0x41b5b475b17571b4b7a4547374534372753242b174915471b4514351)) = box21995_1_gram32_run32 := by decide +kernel

private theorem box21995_1_gram32_run : box21995_1_gram31_left.bind (run row21995Orientation.signs 46 0x41b5b475b17571b4b7a4547374534372753242b174915471b4514351b7415431423197b0b46074ba738543759783745371537053b7327532713254b191b0b690b490b460321074ba7385b7327532b3514351b251b051325021505310) = box21995_1_gram32_run32 :=
  run_from_eq row21995Orientation.signs 32 14 0x41b5b475b17571b4b7a4547374534372753242b174915471b4514351b7415431423197b0b46074ba738543759783745371537053b7327532713254b191b0b690b490b460321074ba7385b7327532b3514351b251b051325021505310 box21995_1_gram32_run0_eq (box21995_1_gram32_run32_eq)

def box21995_1_gram32 : Tree 12 := .close 46 0x41b5b475b17571b4b7a4547374534372753242b174915471b4514351b7415431423197b0b46074ba738543759783745371537053b7327532713254b191b0b690b490b460321074ba7385b7327532b3514351b251b051325021505310
private theorem box21995_1_gram32_checked : box21995_1_gram32.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram31_left = true :=
  Tree.checkToFrom_close_eq box21995_1_gram32_run (by decide +kernel)

private def box21995_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram31_right.bind (run row21995Orientation.signs 32 0x41a774b5a1b571b5b475a1b471b4b7a4a574b75474534372753274b15471b4515431423174ba73854375b7a4b753745371537532713243515431321074ba73854375b7532153753254b143b0b460321074ba7385b75321537532b351b051325021505310))).map Grid.toRows)
private def box21995_1_gram33_run0 : Option (Grid 12) := box21995_1_gram33_run0Rows.map Grid.ofRows
private theorem box21995_1_gram33_run0_eq : (box21995_1_gram31_right.bind (run row21995Orientation.signs 32 0x41a774b5a1b571b5b475a1b471b4b7a4a574b75474534372753274b15471b4515431423174ba73854375b7a4b753745371537532713243515431321074ba73854375b7532153753254b143b0b460321074ba7385b75321537532b351b051325021505310)) = box21995_1_gram33_run0 := by decide +kernel

private def box21995_1_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram33_run0.bind (run row21995Orientation.signs 18 0x41a774b5a1b571b5b475a1b471b4b7a4a574b75474534372753274b15471b45154314231))).map Grid.toRows)
private def box21995_1_gram33_run32 : Option (Grid 12) := box21995_1_gram33_run32Rows.map Grid.ofRows
private theorem box21995_1_gram33_run32_eq : (box21995_1_gram33_run0.bind (run row21995Orientation.signs 18 0x41a774b5a1b571b5b475a1b471b4b7a4a574b75474534372753274b15471b45154314231)) = box21995_1_gram33_run32 := by decide +kernel

private theorem box21995_1_gram33_run : box21995_1_gram31_right.bind (run row21995Orientation.signs 50 0x41a774b5a1b571b5b475a1b471b4b7a4a574b75474534372753274b15471b4515431423174ba73854375b7a4b753745371537532713243515431321074ba73854375b7532153753254b143b0b460321074ba7385b75321537532b351b051325021505310) = box21995_1_gram33_run32 :=
  run_from_eq row21995Orientation.signs 32 18 0x41a774b5a1b571b5b475a1b471b4b7a4a574b75474534372753274b15471b4515431423174ba73854375b7a4b753745371537532713243515431321074ba73854375b7532153753254b143b0b460321074ba7385b75321537532b351b051325021505310 box21995_1_gram33_run0_eq (box21995_1_gram33_run32_eq)

def box21995_1_gram33 : Tree 12 := .close 50 0x41a774b5a1b571b5b475a1b471b4b7a4a574b75474534372753274b15471b4515431423174ba73854375b7a4b753745371537532713243515431321074ba73854375b7532153753254b143b0b460321074ba7385b75321537532b351b051325021505310
private theorem box21995_1_gram33_checked : box21995_1_gram33.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram31_right = true :=
  Tree.checkToFrom_close_eq box21995_1_gram33_run (by decide +kernel)

def box21995_1_gram31 : Tree 12 := .split 10 0x738575327385753254b1b46073857532b690b051 0 5 (193727762725885) box21995_1_gram32 box21995_1_gram33
private theorem box21995_1_gram31_checked : box21995_1_gram31.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram27_right = true :=
  Tree.checkToFrom_split_eq box21995_1_gram31_run box21995_1_gram31_left_eq box21995_1_gram31_right_eq box21995_1_gram32_checked box21995_1_gram33_checked

def box21995_1_gram27 : Tree 12 := .split 10 0x7385753232107385215375323210215321505310 1 11 (97738368295837) box21995_1_gram28 box21995_1_gram31
private theorem box21995_1_gram27_checked : box21995_1_gram27.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram21_right = true :=
  Tree.checkToFrom_split_eq box21995_1_gram27_run box21995_1_gram27_left_eq box21995_1_gram27_right_eq box21995_1_gram28_checked box21995_1_gram31_checked

def box21995_1_gram21 : Tree 12 := .split 1 0x98b1 0 5 (182928770499391) box21995_1_gram22 box21995_1_gram27
theorem box21995_1_gram21_checked : box21995_1_gram21.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram9_right = true :=
  Tree.checkToFrom_split_eq box21995_1_gram21_run box21995_1_gram21_left_eq box21995_1_gram21_right_eq box21995_1_gram22_checked box21995_1_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
