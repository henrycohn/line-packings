module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box02.Bounds

/-! # Gram checks for row 21995 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_2_gram27_run : box21995_2_gram11_right.bind (run row21995Orientation.signs 0 0x0) = box21995_2_gram11_right :=
  run_from_zero row21995Orientation.signs 0 box21995_2_gram11_right

private def box21995_2_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram11_right 0 0 0 5 (183316780378975) false).map Grid.toRows)
private def box21995_2_gram27_left : Option (Grid 12) := box21995_2_gram27_leftRows.map Grid.ofRows
private theorem box21995_2_gram27_left_eq : splitChild? row21995Orientation.signs box21995_2_gram11_right 0 0 0 5 (183316780378975) false = box21995_2_gram27_left := by decide +kernel

private def box21995_2_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram11_right 0 0 0 5 (183316780378975) true).map Grid.toRows)
private def box21995_2_gram27_right : Option (Grid 12) := box21995_2_gram27_rightRows.map Grid.ofRows
private theorem box21995_2_gram27_right_eq : splitChild? row21995Orientation.signs box21995_2_gram11_right 0 0 0 5 (183316780378975) true = box21995_2_gram27_right := by decide +kernel

private def box21995_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram27_left.bind (run row21995Orientation.signs 8 0x21532130321021303210738521505310))).map Grid.toRows)
private def box21995_2_gram28_run0 : Option (Grid 12) := box21995_2_gram28_run0Rows.map Grid.ofRows
private theorem box21995_2_gram28_run0_eq : (box21995_2_gram27_left.bind (run row21995Orientation.signs 8 0x21532130321021303210738521505310)) = box21995_2_gram28_run0 := by decide +kernel

private theorem box21995_2_gram28_run : box21995_2_gram27_left.bind (run row21995Orientation.signs 8 0x21532130321021303210738521505310) = box21995_2_gram28_run0 :=
  box21995_2_gram28_run0_eq

private def box21995_2_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram28_run0 0 0 1 11 (98503444083134) false).map Grid.toRows)
private def box21995_2_gram28_left : Option (Grid 12) := box21995_2_gram28_leftRows.map Grid.ofRows
private theorem box21995_2_gram28_left_eq : splitChild? row21995Orientation.signs box21995_2_gram28_run0 0 0 1 11 (98503444083134) false = box21995_2_gram28_left := by decide +kernel

private def box21995_2_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram28_run0 0 0 1 11 (98503444083134) true).map Grid.toRows)
private def box21995_2_gram28_right : Option (Grid 12) := box21995_2_gram28_rightRows.map Grid.ofRows
private theorem box21995_2_gram28_right_eq : splitChild? row21995Orientation.signs box21995_2_gram28_run0 0 0 1 11 (98503444083134) true = box21995_2_gram28_right := by decide +kernel

private def box21995_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram28_left.bind (run row21995Orientation.signs 13 0xb4607385753254b1b690b490b460738575327032b05121303210))).map Grid.toRows)
private def box21995_2_gram29_run0 : Option (Grid 12) := box21995_2_gram29_run0Rows.map Grid.ofRows
private theorem box21995_2_gram29_run0_eq : (box21995_2_gram28_left.bind (run row21995Orientation.signs 13 0xb4607385753254b1b690b490b460738575327032b05121303210)) = box21995_2_gram29_run0 := by decide +kernel

private theorem box21995_2_gram29_run : box21995_2_gram28_left.bind (run row21995Orientation.signs 13 0xb4607385753254b1b690b490b460738575327032b05121303210) = box21995_2_gram29_run0 :=
  box21995_2_gram29_run0_eq

private def box21995_2_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram29_run0 0 0 0 5 (172527075138806) false).map Grid.toRows)
private def box21995_2_gram29_left : Option (Grid 12) := box21995_2_gram29_leftRows.map Grid.ofRows
private theorem box21995_2_gram29_left_eq : splitChild? row21995Orientation.signs box21995_2_gram29_run0 0 0 0 5 (172527075138806) false = box21995_2_gram29_left := by decide +kernel

private def box21995_2_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram29_run0 0 0 0 5 (172527075138806) true).map Grid.toRows)
private def box21995_2_gram29_right : Option (Grid 12) := box21995_2_gram29_rightRows.map Grid.ofRows
private theorem box21995_2_gram29_right_eq : splitChild? row21995Orientation.signs box21995_2_gram29_run0 0 0 0 5 (172527075138806) true = box21995_2_gram29_right := by decide +kernel

private def box21995_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram29_left.bind (run row21995Orientation.signs 31 0xb174b453745343727532713242b1b78154717451b741b490b46094602130321074ba7385718581537153b7327532b351b251b05140517450325021505310))).map Grid.toRows)
private def box21995_2_gram30_run0 : Option (Grid 12) := box21995_2_gram30_run0Rows.map Grid.ofRows
private theorem box21995_2_gram30_run0_eq : (box21995_2_gram29_left.bind (run row21995Orientation.signs 31 0xb174b453745343727532713242b1b78154717451b741b490b46094602130321074ba7385718581537153b7327532b351b251b05140517450325021505310)) = box21995_2_gram30_run0 := by decide +kernel

private theorem box21995_2_gram30_run : box21995_2_gram29_left.bind (run row21995Orientation.signs 31 0xb174b453745343727532713242b1b78154717451b741b490b46094602130321074ba7385718581537153b7327532b351b251b05140517450325021505310) = box21995_2_gram30_run0 :=
  box21995_2_gram30_run0_eq

def box21995_2_gram30 : Tree 12 := .close 31 0xb174b453745343727532713242b1b78154717451b741b490b46094602130321074ba7385718581537153b7327532b351b251b05140517450325021505310
private theorem box21995_2_gram30_checked : box21995_2_gram30.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram29_left = true :=
  Tree.checkToFrom_close_eq box21995_2_gram30_run (by decide +kernel)

private def box21995_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram29_right.bind (run row21995Orientation.signs 23 0x54b1b4715471745174ba7153b7327532713254b1b781b460321073857153b76275327132b351b251b05121505310))).map Grid.toRows)
private def box21995_2_gram31_run0 : Option (Grid 12) := box21995_2_gram31_run0Rows.map Grid.ofRows
private theorem box21995_2_gram31_run0_eq : (box21995_2_gram29_right.bind (run row21995Orientation.signs 23 0x54b1b4715471745174ba7153b7327532713254b1b781b460321073857153b76275327132b351b251b05121505310)) = box21995_2_gram31_run0 := by decide +kernel

private theorem box21995_2_gram31_run : box21995_2_gram29_right.bind (run row21995Orientation.signs 23 0x54b1b4715471745174ba7153b7327532713254b1b781b460321073857153b76275327132b351b251b05121505310) = box21995_2_gram31_run0 :=
  box21995_2_gram31_run0_eq

def box21995_2_gram31 : Tree 12 := .close 23 0x54b1b4715471745174ba7153b7327532713254b1b781b460321073857153b76275327132b351b251b05121505310
private theorem box21995_2_gram31_checked : box21995_2_gram31.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram29_right = true :=
  Tree.checkToFrom_close_eq box21995_2_gram31_run (by decide +kernel)

def box21995_2_gram29 : Tree 12 := .split 13 0xb4607385753254b1b690b490b460738575327032b05121303210 0 5 (172527075138806) box21995_2_gram30 box21995_2_gram31
private theorem box21995_2_gram29_checked : box21995_2_gram29.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram28_left = true :=
  Tree.checkToFrom_split_eq box21995_2_gram29_run box21995_2_gram29_left_eq box21995_2_gram29_right_eq box21995_2_gram30_checked box21995_2_gram31_checked

private def box21995_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram28_right.bind (run row21995Orientation.signs 12 0x7385753254b1b46073857532b69073857532b05121303210))).map Grid.toRows)
private def box21995_2_gram32_run0 : Option (Grid 12) := box21995_2_gram32_run0Rows.map Grid.ofRows
private theorem box21995_2_gram32_run0_eq : (box21995_2_gram28_right.bind (run row21995Orientation.signs 12 0x7385753254b1b46073857532b69073857532b05121303210)) = box21995_2_gram32_run0 := by decide +kernel

private theorem box21995_2_gram32_run : box21995_2_gram28_right.bind (run row21995Orientation.signs 12 0x7385753254b1b46073857532b69073857532b05121303210) = box21995_2_gram32_run0 :=
  box21995_2_gram32_run0_eq

private def box21995_2_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram32_run0 0 0 0 5 (172527075138806) false).map Grid.toRows)
private def box21995_2_gram32_left : Option (Grid 12) := box21995_2_gram32_leftRows.map Grid.ofRows
private theorem box21995_2_gram32_left_eq : splitChild? row21995Orientation.signs box21995_2_gram32_run0 0 0 0 5 (172527075138806) false = box21995_2_gram32_left := by decide +kernel

private def box21995_2_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram32_run0 0 0 0 5 (172527075138806) true).map Grid.toRows)
private def box21995_2_gram32_right : Option (Grid 12) := box21995_2_gram32_rightRows.map Grid.ofRows
private theorem box21995_2_gram32_right_eq : splitChild? row21995Orientation.signs box21995_2_gram32_run0 0 0 0 5 (172527075138806) true = box21995_2_gram32_right := by decide +kernel

private def box21995_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram32_left.bind (run row21995Orientation.signs 18 0x97819871974191b074ba97b8718598b381537153b7327532b351b251b051325021505310))).map Grid.toRows)
private def box21995_2_gram33_run0 : Option (Grid 12) := box21995_2_gram33_run0Rows.map Grid.ofRows
private theorem box21995_2_gram33_run0_eq : (box21995_2_gram32_left.bind (run row21995Orientation.signs 18 0x97819871974191b074ba97b8718598b381537153b7327532b351b251b051325021505310)) = box21995_2_gram33_run0 := by decide +kernel

private theorem box21995_2_gram33_run : box21995_2_gram32_left.bind (run row21995Orientation.signs 18 0x97819871974191b074ba97b8718598b381537153b7327532b351b251b051325021505310) = box21995_2_gram33_run0 :=
  box21995_2_gram33_run0_eq

def box21995_2_gram33 : Tree 12 := .close 18 0x97819871974191b074ba97b8718598b381537153b7327532b351b251b051325021505310
private theorem box21995_2_gram33_checked : box21995_2_gram33.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram32_left = true :=
  Tree.checkToFrom_close_eq box21995_2_gram33_run (by decide +kernel)

private def box21995_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram32_right.bind (run row21995Orientation.signs 25 0x41b5b475b7a47453437275325471b7414231b4607450321074ba73857153b732753271327032b351b251b051325021505310))).map Grid.toRows)
private def box21995_2_gram34_run0 : Option (Grid 12) := box21995_2_gram34_run0Rows.map Grid.ofRows
private theorem box21995_2_gram34_run0_eq : (box21995_2_gram32_right.bind (run row21995Orientation.signs 25 0x41b5b475b7a47453437275325471b7414231b4607450321074ba73857153b732753271327032b351b251b051325021505310)) = box21995_2_gram34_run0 := by decide +kernel

private theorem box21995_2_gram34_run : box21995_2_gram32_right.bind (run row21995Orientation.signs 25 0x41b5b475b7a47453437275325471b7414231b4607450321074ba73857153b732753271327032b351b251b051325021505310) = box21995_2_gram34_run0 :=
  box21995_2_gram34_run0_eq

def box21995_2_gram34 : Tree 12 := .close 25 0x41b5b475b7a47453437275325471b7414231b4607450321074ba73857153b732753271327032b351b251b051325021505310
private theorem box21995_2_gram34_checked : box21995_2_gram34.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram32_right = true :=
  Tree.checkToFrom_close_eq box21995_2_gram34_run (by decide +kernel)

def box21995_2_gram32 : Tree 12 := .split 12 0x7385753254b1b46073857532b69073857532b05121303210 0 5 (172527075138806) box21995_2_gram33 box21995_2_gram34
private theorem box21995_2_gram32_checked : box21995_2_gram32.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram28_right = true :=
  Tree.checkToFrom_split_eq box21995_2_gram32_run box21995_2_gram32_left_eq box21995_2_gram32_right_eq box21995_2_gram33_checked box21995_2_gram34_checked

def box21995_2_gram28 : Tree 12 := .split 8 0x21532130321021303210738521505310 1 11 (98503444083134) box21995_2_gram29 box21995_2_gram32
private theorem box21995_2_gram28_checked : box21995_2_gram28.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram27_left = true :=
  Tree.checkToFrom_split_eq box21995_2_gram28_run box21995_2_gram28_left_eq box21995_2_gram28_right_eq box21995_2_gram29_checked box21995_2_gram32_checked

private theorem box21995_2_gram35_run : box21995_2_gram27_right.bind (run row21995Orientation.signs 0 0x0) = box21995_2_gram27_right :=
  run_from_zero row21995Orientation.signs 0 box21995_2_gram27_right

private def box21995_2_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram27_right 0 0 1 11 (98503444083134) false).map Grid.toRows)
private def box21995_2_gram35_left : Option (Grid 12) := box21995_2_gram35_leftRows.map Grid.ofRows
private theorem box21995_2_gram35_left_eq : splitChild? row21995Orientation.signs box21995_2_gram27_right 0 0 1 11 (98503444083134) false = box21995_2_gram35_left := by decide +kernel

private def box21995_2_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram27_right 0 0 1 11 (98503444083134) true).map Grid.toRows)
private def box21995_2_gram35_right : Option (Grid 12) := box21995_2_gram35_rightRows.map Grid.ofRows
private theorem box21995_2_gram35_right_eq : splitChild? row21995Orientation.signs box21995_2_gram27_right 0 0 1 11 (98503444083134) true = box21995_2_gram35_right := by decide +kernel

private theorem box21995_2_gram36_run : box21995_2_gram35_left.bind (run row21995Orientation.signs 0 0x0) = box21995_2_gram35_left :=
  run_from_zero row21995Orientation.signs 0 box21995_2_gram35_left

private def box21995_2_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram35_left 0 0 0 5 (194106485619143) false).map Grid.toRows)
private def box21995_2_gram36_left : Option (Grid 12) := box21995_2_gram36_leftRows.map Grid.ofRows
private theorem box21995_2_gram36_left_eq : splitChild? row21995Orientation.signs box21995_2_gram35_left 0 0 0 5 (194106485619143) false = box21995_2_gram36_left := by decide +kernel

private def box21995_2_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram35_left 0 0 0 5 (194106485619143) true).map Grid.toRows)
private def box21995_2_gram36_right : Option (Grid 12) := box21995_2_gram36_rightRows.map Grid.ofRows
private theorem box21995_2_gram36_right_eq : splitChild? row21995Orientation.signs box21995_2_gram35_left 0 0 0 5 (194106485619143) true = box21995_2_gram36_right := by decide +kernel

private def box21995_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram36_left.bind (run row21995Orientation.signs 32 0x74bab78174517532749173859783715397627652753271327385753254b1b46073858253b762753265b192b091b061b0b6903210738598b3b351b251b05121505310))).map Grid.toRows)
private def box21995_2_gram37_run0 : Option (Grid 12) := box21995_2_gram37_run0Rows.map Grid.ofRows
private theorem box21995_2_gram37_run0_eq : (box21995_2_gram36_left.bind (run row21995Orientation.signs 32 0x74bab78174517532749173859783715397627652753271327385753254b1b46073858253b762753265b192b091b061b0b6903210738598b3b351b251b05121505310)) = box21995_2_gram37_run0 := by decide +kernel

private def box21995_2_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram37_run0.bind (run row21995Orientation.signs 1 0x74ba))).map Grid.toRows)
private def box21995_2_gram37_run32 : Option (Grid 12) := box21995_2_gram37_run32Rows.map Grid.ofRows
private theorem box21995_2_gram37_run32_eq : (box21995_2_gram37_run0.bind (run row21995Orientation.signs 1 0x74ba)) = box21995_2_gram37_run32 := by decide +kernel

private theorem box21995_2_gram37_run : box21995_2_gram36_left.bind (run row21995Orientation.signs 33 0x74bab78174517532749173859783715397627652753271327385753254b1b46073858253b762753265b192b091b061b0b6903210738598b3b351b251b05121505310) = box21995_2_gram37_run32 :=
  run_from_eq row21995Orientation.signs 32 1 0x74bab78174517532749173859783715397627652753271327385753254b1b46073858253b762753265b192b091b061b0b6903210738598b3b351b251b05121505310 box21995_2_gram37_run0_eq (box21995_2_gram37_run32_eq)

private def box21995_2_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram37_run32 0 0 1 11 (92592735928902) false).map Grid.toRows)
private def box21995_2_gram37_left : Option (Grid 12) := box21995_2_gram37_leftRows.map Grid.ofRows
private theorem box21995_2_gram37_left_eq : splitChild? row21995Orientation.signs box21995_2_gram37_run32 0 0 1 11 (92592735928902) false = box21995_2_gram37_left := by decide +kernel

private def box21995_2_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram37_run32 0 0 1 11 (92592735928902) true).map Grid.toRows)
private def box21995_2_gram37_right : Option (Grid 12) := box21995_2_gram37_rightRows.map Grid.ofRows
private theorem box21995_2_gram37_right_eq : splitChild? row21995Orientation.signs box21995_2_gram37_run32 0 0 1 11 (92592735928902) true = box21995_2_gram37_right := by decide +kernel

private def box21995_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram37_left.bind (run row21995Orientation.signs 32 0xa18771b571b4b7a4a194a164a854a5b3547374534372b7327532a5b15481b45184517451435154314231a6b091b0b460946074baa3b884a7a087738543757194a16497839083745343729762b7327532713254b1a891548143514051a6b043b092b091b061b0b690b460b31074ba84a7a08773858475a1b498b380537053a8b2a0b2b73285b174b154b142b1b781b351b251b051))).map Grid.toRows)
private def box21995_2_gram38_run0 : Option (Grid 12) := box21995_2_gram38_run0Rows.map Grid.ofRows
private theorem box21995_2_gram38_run0_eq : (box21995_2_gram37_left.bind (run row21995Orientation.signs 32 0xa18771b571b4b7a4a194a164a854a5b3547374534372b7327532a5b15481b45184517451435154314231a6b091b0b460946074baa3b884a7a087738543757194a16497839083745343729762b7327532713254b1a891548143514051a6b043b092b091b061b0b690b460b31074ba84a7a08773858475a1b498b380537053a8b2a0b2b73285b174b154b142b1b781b351b251b051)) = box21995_2_gram38_run0 := by decide +kernel

private def box21995_2_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram38_run0.bind (run row21995Orientation.signs 32 0xa18771b571b4b7a4a194a164a854a5b3547374534372b7327532a5b15481b45184517451435154314231a6b091b0b460946074baa3b884a7a087738543757194a16497839083745343729762b7327532713254b1))).map Grid.toRows)
private def box21995_2_gram38_run32 : Option (Grid 12) := box21995_2_gram38_run32Rows.map Grid.ofRows
private theorem box21995_2_gram38_run32_eq : (box21995_2_gram38_run0.bind (run row21995Orientation.signs 32 0xa18771b571b4b7a4a194a164a854a5b3547374534372b7327532a5b15481b45184517451435154314231a6b091b0b460946074baa3b884a7a087738543757194a16497839083745343729762b7327532713254b1)) = box21995_2_gram38_run32 := by decide +kernel

private def box21995_2_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram38_run32.bind (run row21995Orientation.signs 10 0xa18771b571b4b7a4a194a164a854a5b354737453))).map Grid.toRows)
private def box21995_2_gram38_run64 : Option (Grid 12) := box21995_2_gram38_run64Rows.map Grid.ofRows
private theorem box21995_2_gram38_run64_eq : (box21995_2_gram38_run32.bind (run row21995Orientation.signs 10 0xa18771b571b4b7a4a194a164a854a5b354737453)) = box21995_2_gram38_run64 := by decide +kernel

private theorem box21995_2_gram38_run : box21995_2_gram37_left.bind (run row21995Orientation.signs 74 0xa18771b571b4b7a4a194a164a854a5b3547374534372b7327532a5b15481b45184517451435154314231a6b091b0b460946074baa3b884a7a087738543757194a16497839083745343729762b7327532713254b1a891548143514051a6b043b092b091b061b0b690b460b31074ba84a7a08773858475a1b498b380537053a8b2a0b2b73285b174b154b142b1b781b351b251b051) = box21995_2_gram38_run64 :=
  run_from_eq row21995Orientation.signs 32 42 0xa18771b571b4b7a4a194a164a854a5b3547374534372b7327532a5b15481b45184517451435154314231a6b091b0b460946074baa3b884a7a087738543757194a16497839083745343729762b7327532713254b1a891548143514051a6b043b092b091b061b0b690b460b31074ba84a7a08773858475a1b498b380537053a8b2a0b2b73285b174b154b142b1b781b351b251b051 box21995_2_gram38_run0_eq (run_from_eq row21995Orientation.signs 32 10 0xa18771b571b4b7a4a194a164a854a5b3547374534372b7327532a5b15481b45184517451435154314231a6b091b0b460946074baa3b884a7a087738543757194a16497839083745343729762b7327532713254b1 box21995_2_gram38_run32_eq (box21995_2_gram38_run64_eq))

def box21995_2_gram38 : Tree 12 := .close 74 0xa18771b571b4b7a4a194a164a854a5b3547374534372b7327532a5b15481b45184517451435154314231a6b091b0b460946074baa3b884a7a087738543757194a16497839083745343729762b7327532713254b1a891548143514051a6b043b092b091b061b0b690b460b31074ba84a7a08773858475a1b498b380537053a8b2a0b2b73285b174b154b142b1b781b351b251b051
private theorem box21995_2_gram38_checked : box21995_2_gram38.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram37_left = true :=
  Tree.checkToFrom_close_eq box21995_2_gram38_run (by decide +kernel)

private def box21995_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram37_right.bind (run row21995Orientation.signs 25 0x75417431543174ba4375716454737652b73275327132435143b0b460b31074ba73854375b73285b165b154b1b351b251b051))).map Grid.toRows)
private def box21995_2_gram39_run0 : Option (Grid 12) := box21995_2_gram39_run0Rows.map Grid.ofRows
private theorem box21995_2_gram39_run0_eq : (box21995_2_gram37_right.bind (run row21995Orientation.signs 25 0x75417431543174ba4375716454737652b73275327132435143b0b460b31074ba73854375b73285b165b154b1b351b251b051)) = box21995_2_gram39_run0 := by decide +kernel

private theorem box21995_2_gram39_run : box21995_2_gram37_right.bind (run row21995Orientation.signs 25 0x75417431543174ba4375716454737652b73275327132435143b0b460b31074ba73854375b73285b165b154b1b351b251b051) = box21995_2_gram39_run0 :=
  box21995_2_gram39_run0_eq

def box21995_2_gram39 : Tree 12 := .close 25 0x75417431543174ba4375716454737652b73275327132435143b0b460b31074ba73854375b73285b165b154b1b351b251b051
private theorem box21995_2_gram39_checked : box21995_2_gram39.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram37_right = true :=
  Tree.checkToFrom_close_eq box21995_2_gram39_run (by decide +kernel)

def box21995_2_gram37 : Tree 12 := .split 33 0x74bab78174517532749173859783715397627652753271327385753254b1b46073858253b762753265b192b091b061b0b6903210738598b3b351b251b05121505310 1 11 (92592735928902) box21995_2_gram38 box21995_2_gram39
private theorem box21995_2_gram37_checked : box21995_2_gram37.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram36_left = true :=
  Tree.checkToFrom_split_eq box21995_2_gram37_run box21995_2_gram37_left_eq box21995_2_gram37_right_eq box21995_2_gram38_checked box21995_2_gram39_checked

private def box21995_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram36_right.bind (run row21995Orientation.signs 32 0x73857532713273857532738575323210a3b873852153a8b27532b251b4603210b690946073859083825321537532321098b321538053b351b051325021505310))).map Grid.toRows)
private def box21995_2_gram40_run0 : Option (Grid 12) := box21995_2_gram40_run0Rows.map Grid.ofRows
private theorem box21995_2_gram40_run0_eq : (box21995_2_gram36_right.bind (run row21995Orientation.signs 32 0x73857532713273857532738575323210a3b873852153a8b27532b251b4603210b690946073859083825321537532321098b321538053b351b051325021505310)) = box21995_2_gram40_run0 := by decide +kernel

private theorem box21995_2_gram40_run : box21995_2_gram36_right.bind (run row21995Orientation.signs 32 0x73857532713273857532738575323210a3b873852153a8b27532b251b4603210b690946073859083825321537532321098b321538053b351b051325021505310) = box21995_2_gram40_run0 :=
  box21995_2_gram40_run0_eq

private def box21995_2_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram40_run0 0 0 1 11 (92592735928902) false).map Grid.toRows)
private def box21995_2_gram40_left : Option (Grid 12) := box21995_2_gram40_leftRows.map Grid.ofRows
private theorem box21995_2_gram40_left_eq : splitChild? row21995Orientation.signs box21995_2_gram40_run0 0 0 1 11 (92592735928902) false = box21995_2_gram40_left := by decide +kernel

private def box21995_2_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram40_run0 0 0 1 11 (92592735928902) true).map Grid.toRows)
private def box21995_2_gram40_right : Option (Grid 12) := box21995_2_gram40_rightRows.map Grid.ofRows
private theorem box21995_2_gram40_right_eq : splitChild? row21995Orientation.signs box21995_2_gram40_run0 0 0 1 11 (92592735928902) true = box21995_2_gram40_right := by decide +kernel

private def box21995_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram40_left.bind (run row21995Orientation.signs 32 0xa1b881a7a187a194a1647164a8547453765275327132a5b165b154b18491548191b061b0b690a690b490946074ba84a7a164849390837453a8b2435143b061b0a690b46074ba738598b3a0b3a0b285b154b1b781b351b251b051))).map Grid.toRows)
private def box21995_2_gram41_run0 : Option (Grid 12) := box21995_2_gram41_run0Rows.map Grid.ofRows
private theorem box21995_2_gram41_run0_eq : (box21995_2_gram40_left.bind (run row21995Orientation.signs 32 0xa1b881a7a187a194a1647164a8547453765275327132a5b165b154b18491548191b061b0b690a690b490946074ba84a7a164849390837453a8b2435143b061b0a690b46074ba738598b3a0b3a0b285b154b1b781b351b251b051)) = box21995_2_gram41_run0 := by decide +kernel

private def box21995_2_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram41_run0.bind (run row21995Orientation.signs 13 0xa1b881a7a187a194a1647164a8547453765275327132a5b165b1))).map Grid.toRows)
private def box21995_2_gram41_run32 : Option (Grid 12) := box21995_2_gram41_run32Rows.map Grid.ofRows
private theorem box21995_2_gram41_run32_eq : (box21995_2_gram41_run0.bind (run row21995Orientation.signs 13 0xa1b881a7a187a194a1647164a8547453765275327132a5b165b1)) = box21995_2_gram41_run32 := by decide +kernel

private theorem box21995_2_gram41_run : box21995_2_gram40_left.bind (run row21995Orientation.signs 45 0xa1b881a7a187a194a1647164a8547453765275327132a5b165b154b18491548191b061b0b690a690b490946074ba84a7a164849390837453a8b2435143b061b0a690b46074ba738598b3a0b3a0b285b154b1b781b351b251b051) = box21995_2_gram41_run32 :=
  run_from_eq row21995Orientation.signs 32 13 0xa1b881a7a187a194a1647164a8547453765275327132a5b165b154b18491548191b061b0b690a690b490946074ba84a7a164849390837453a8b2435143b061b0a690b46074ba738598b3a0b3a0b285b154b1b781b351b251b051 box21995_2_gram41_run0_eq (box21995_2_gram41_run32_eq)

def box21995_2_gram41 : Tree 12 := .close 45 0xa1b881a7a187a194a1647164a8547453765275327132a5b165b154b18491548191b061b0b690a690b490946074ba84a7a164849390837453a8b2435143b061b0a690b46074ba738598b3a0b3a0b285b154b1b781b351b251b051
private theorem box21995_2_gram41_checked : box21995_2_gram41.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram40_left = true :=
  Tree.checkToFrom_close_eq box21995_2_gram41_run (by decide +kernel)

private def box21995_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram40_right.bind (run row21995Orientation.signs 32 0xa1b881a7a187a1947194a164a85474539762765275327132a5b165b154b184919781548191b061b0b690a690b490946074ba84a773857194a16484939783928390837453a8b2976276527532713265b154b1b781435143b091b061b0b690a690b46074ba738598b392b3a0b38253a0b27532713285b154b1b781b351b251b051))).map Grid.toRows)
private def box21995_2_gram42_run0 : Option (Grid 12) := box21995_2_gram42_run0Rows.map Grid.ofRows
private theorem box21995_2_gram42_run0_eq : (box21995_2_gram40_right.bind (run row21995Orientation.signs 32 0xa1b881a7a187a1947194a164a85474539762765275327132a5b165b154b184919781548191b061b0b690a690b490946074ba84a773857194a16484939783928390837453a8b2976276527532713265b154b1b781435143b091b061b0b690a690b46074ba738598b392b3a0b38253a0b27532713285b154b1b781b351b251b051)) = box21995_2_gram42_run0 := by decide +kernel

private def box21995_2_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram42_run0.bind (run row21995Orientation.signs 32 0xa1b881a7a187a1947194a164a85474539762765275327132a5b165b154b184919781548191b061b0b690a690b490946074ba84a773857194a164849397839283))).map Grid.toRows)
private def box21995_2_gram42_run32 : Option (Grid 12) := box21995_2_gram42_run32Rows.map Grid.ofRows
private theorem box21995_2_gram42_run32_eq : (box21995_2_gram42_run0.bind (run row21995Orientation.signs 32 0xa1b881a7a187a1947194a164a85474539762765275327132a5b165b154b184919781548191b061b0b690a690b490946074ba84a773857194a164849397839283)) = box21995_2_gram42_run32 := by decide +kernel

private theorem box21995_2_gram42_run : box21995_2_gram40_right.bind (run row21995Orientation.signs 64 0xa1b881a7a187a1947194a164a85474539762765275327132a5b165b154b184919781548191b061b0b690a690b490946074ba84a773857194a16484939783928390837453a8b2976276527532713265b154b1b781435143b091b061b0b690a690b46074ba738598b392b3a0b38253a0b27532713285b154b1b781b351b251b051) = box21995_2_gram42_run32 :=
  run_from_eq row21995Orientation.signs 32 32 0xa1b881a7a187a1947194a164a85474539762765275327132a5b165b154b184919781548191b061b0b690a690b490946074ba84a773857194a16484939783928390837453a8b2976276527532713265b154b1b781435143b091b061b0b690a690b46074ba738598b392b3a0b38253a0b27532713285b154b1b781b351b251b051 box21995_2_gram42_run0_eq (box21995_2_gram42_run32_eq)

def box21995_2_gram42 : Tree 12 := .close 64 0xa1b881a7a187a1947194a164a85474539762765275327132a5b165b154b184919781548191b061b0b690a690b490946074ba84a773857194a16484939783928390837453a8b2976276527532713265b154b1b781435143b091b061b0b690a690b46074ba738598b392b3a0b38253a0b27532713285b154b1b781b351b251b051
private theorem box21995_2_gram42_checked : box21995_2_gram42.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram40_right = true :=
  Tree.checkToFrom_close_eq box21995_2_gram42_run (by decide +kernel)

def box21995_2_gram40 : Tree 12 := .split 32 0x73857532713273857532738575323210a3b873852153a8b27532b251b4603210b690946073859083825321537532321098b321538053b351b051325021505310 1 11 (92592735928902) box21995_2_gram41 box21995_2_gram42
private theorem box21995_2_gram40_checked : box21995_2_gram40.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram36_right = true :=
  Tree.checkToFrom_split_eq box21995_2_gram40_run box21995_2_gram40_left_eq box21995_2_gram40_right_eq box21995_2_gram41_checked box21995_2_gram42_checked

def box21995_2_gram36 : Tree 12 := .split 0 0x0 0 5 (194106485619143) box21995_2_gram37 box21995_2_gram40
private theorem box21995_2_gram36_checked : box21995_2_gram36.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram35_left = true :=
  Tree.checkToFrom_split_eq box21995_2_gram36_run box21995_2_gram36_left_eq box21995_2_gram36_right_eq box21995_2_gram37_checked box21995_2_gram40_checked

private theorem box21995_2_gram43_run : box21995_2_gram35_right.bind (run row21995Orientation.signs 0 0x0) = box21995_2_gram35_right :=
  run_from_zero row21995Orientation.signs 0 box21995_2_gram35_right

private def box21995_2_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram35_right 0 0 0 5 (194106485619143) false).map Grid.toRows)
private def box21995_2_gram43_left : Option (Grid 12) := box21995_2_gram43_leftRows.map Grid.ofRows
private theorem box21995_2_gram43_left_eq : splitChild? row21995Orientation.signs box21995_2_gram35_right 0 0 0 5 (194106485619143) false = box21995_2_gram43_left := by decide +kernel

private def box21995_2_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram35_right 0 0 0 5 (194106485619143) true).map Grid.toRows)
private def box21995_2_gram43_right : Option (Grid 12) := box21995_2_gram43_rightRows.map Grid.ofRows
private theorem box21995_2_gram43_right_eq : splitChild? row21995Orientation.signs box21995_2_gram35_right 0 0 0 5 (194106485619143) true = box21995_2_gram43_right := by decide +kernel

private def box21995_2_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram43_left.bind (run row21995Orientation.signs 32 0xb471b451543174ba4375b7a471947453b732753271325471b4514351543197b074ba73854375978371537053b7327532713254b1b46074ba7385b732753291b0b690b4903210738598b37532b351b251b051325021505310))).map Grid.toRows)
private def box21995_2_gram44_run0 : Option (Grid 12) := box21995_2_gram44_run0Rows.map Grid.ofRows
private theorem box21995_2_gram44_run0_eq : (box21995_2_gram43_left.bind (run row21995Orientation.signs 32 0xb471b451543174ba4375b7a471947453b732753271325471b4514351543197b074ba73854375978371537053b7327532713254b1b46074ba7385b732753291b0b690b4903210738598b37532b351b251b051325021505310)) = box21995_2_gram44_run0 := by decide +kernel

private def box21995_2_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram44_run0.bind (run row21995Orientation.signs 12 0xb471b451543174ba4375b7a471947453b732753271325471))).map Grid.toRows)
private def box21995_2_gram44_run32 : Option (Grid 12) := box21995_2_gram44_run32Rows.map Grid.ofRows
private theorem box21995_2_gram44_run32_eq : (box21995_2_gram44_run0.bind (run row21995Orientation.signs 12 0xb471b451543174ba4375b7a471947453b732753271325471)) = box21995_2_gram44_run32 := by decide +kernel

private theorem box21995_2_gram44_run : box21995_2_gram43_left.bind (run row21995Orientation.signs 44 0xb471b451543174ba4375b7a471947453b732753271325471b4514351543197b074ba73854375978371537053b7327532713254b1b46074ba7385b732753291b0b690b4903210738598b37532b351b251b051325021505310) = box21995_2_gram44_run32 :=
  run_from_eq row21995Orientation.signs 32 12 0xb471b451543174ba4375b7a471947453b732753271325471b4514351543197b074ba73854375978371537053b7327532713254b1b46074ba7385b732753291b0b690b4903210738598b37532b351b251b051325021505310 box21995_2_gram44_run0_eq (box21995_2_gram44_run32_eq)

def box21995_2_gram44 : Tree 12 := .close 44 0xb471b451543174ba4375b7a471947453b732753271325471b4514351543197b074ba73854375978371537053b7327532713254b1b46074ba7385b732753291b0b690b4903210738598b37532b351b251b051325021505310
private theorem box21995_2_gram44_checked : box21995_2_gram44.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram43_left = true :=
  Tree.checkToFrom_close_eq box21995_2_gram44_run (by decide +kernel)

private def box21995_2_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram43_right.bind (run row21995Orientation.signs 21 0x7385b460321021537532b690946032107385908321537532321098b321538053b351b051325021505310))).map Grid.toRows)
private def box21995_2_gram45_run0 : Option (Grid 12) := box21995_2_gram45_run0Rows.map Grid.ofRows
private theorem box21995_2_gram45_run0_eq : (box21995_2_gram43_right.bind (run row21995Orientation.signs 21 0x7385b460321021537532b690946032107385908321537532321098b321538053b351b051325021505310)) = box21995_2_gram45_run0 := by decide +kernel

private theorem box21995_2_gram45_run : box21995_2_gram43_right.bind (run row21995Orientation.signs 21 0x7385b460321021537532b690946032107385908321537532321098b321538053b351b051325021505310) = box21995_2_gram45_run0 :=
  box21995_2_gram45_run0_eq

private def box21995_2_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram45_run0 0 0 1 11 (104414152237366) false).map Grid.toRows)
private def box21995_2_gram45_left : Option (Grid 12) := box21995_2_gram45_leftRows.map Grid.ofRows
private theorem box21995_2_gram45_left_eq : splitChild? row21995Orientation.signs box21995_2_gram45_run0 0 0 1 11 (104414152237366) false = box21995_2_gram45_left := by decide +kernel

private def box21995_2_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram45_run0 0 0 1 11 (104414152237366) true).map Grid.toRows)
private def box21995_2_gram45_right : Option (Grid 12) := box21995_2_gram45_rightRows.map Grid.ofRows
private theorem box21995_2_gram45_right_eq : splitChild? row21995Orientation.signs box21995_2_gram45_run0 0 0 1 11 (104414152237366) true = box21995_2_gram45_right := by decide +kernel

private def box21995_2_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram45_left.bind (run row21995Orientation.signs 32 0x715454737453754343727532713274b142b1b7815471b45174514351734154314231b490946074ba73854375719497839083b7537453976276527532713265b154b1435143b091b061b0b690b46074ba738598b392b3b753753285b154b1b351b251b051))).map Grid.toRows)
private def box21995_2_gram46_run0 : Option (Grid 12) := box21995_2_gram46_run0Rows.map Grid.ofRows
private theorem box21995_2_gram46_run0_eq : (box21995_2_gram45_left.bind (run row21995Orientation.signs 32 0x715454737453754343727532713274b142b1b7815471b45174514351734154314231b490946074ba73854375719497839083b7537453976276527532713265b154b1435143b091b061b0b690b46074ba738598b392b3b753753285b154b1b351b251b051)) = box21995_2_gram46_run0 := by decide +kernel

private def box21995_2_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram46_run0.bind (run row21995Orientation.signs 18 0x715454737453754343727532713274b142b1b7815471b45174514351734154314231b490))).map Grid.toRows)
private def box21995_2_gram46_run32 : Option (Grid 12) := box21995_2_gram46_run32Rows.map Grid.ofRows
private theorem box21995_2_gram46_run32_eq : (box21995_2_gram46_run0.bind (run row21995Orientation.signs 18 0x715454737453754343727532713274b142b1b7815471b45174514351734154314231b490)) = box21995_2_gram46_run32 := by decide +kernel

private theorem box21995_2_gram46_run : box21995_2_gram45_left.bind (run row21995Orientation.signs 50 0x715454737453754343727532713274b142b1b7815471b45174514351734154314231b490946074ba73854375719497839083b7537453976276527532713265b154b1435143b091b061b0b690b46074ba738598b392b3b753753285b154b1b351b251b051) = box21995_2_gram46_run32 :=
  run_from_eq row21995Orientation.signs 32 18 0x715454737453754343727532713274b142b1b7815471b45174514351734154314231b490946074ba73854375719497839083b7537453976276527532713265b154b1435143b091b061b0b690b46074ba738598b392b3b753753285b154b1b351b251b051 box21995_2_gram46_run0_eq (box21995_2_gram46_run32_eq)

def box21995_2_gram46 : Tree 12 := .close 50 0x715454737453754343727532713274b142b1b7815471b45174514351734154314231b490946074ba73854375719497839083b7537453976276527532713265b154b1435143b091b061b0b690b46074ba738598b392b3b753753285b154b1b351b251b051
private theorem box21995_2_gram46_checked : box21995_2_gram46.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram45_left = true :=
  Tree.checkToFrom_close_eq box21995_2_gram46_run (by decide +kernel)

private def box21995_2_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram45_right.bind (run row21995Orientation.signs 31 0x754174ba71947164547343727652b7327532713265b142b17491435143b091b061b0b46074ba738597b39783b753b2537532713285b154b1b351b251b051))).map Grid.toRows)
private def box21995_2_gram47_run0 : Option (Grid 12) := box21995_2_gram47_run0Rows.map Grid.ofRows
private theorem box21995_2_gram47_run0_eq : (box21995_2_gram45_right.bind (run row21995Orientation.signs 31 0x754174ba71947164547343727652b7327532713265b142b17491435143b091b061b0b46074ba738597b39783b753b2537532713285b154b1b351b251b051)) = box21995_2_gram47_run0 := by decide +kernel

private theorem box21995_2_gram47_run : box21995_2_gram45_right.bind (run row21995Orientation.signs 31 0x754174ba71947164547343727652b7327532713265b142b17491435143b091b061b0b46074ba738597b39783b753b2537532713285b154b1b351b251b051) = box21995_2_gram47_run0 :=
  box21995_2_gram47_run0_eq

def box21995_2_gram47 : Tree 12 := .close 31 0x754174ba71947164547343727652b7327532713265b142b17491435143b091b061b0b46074ba738597b39783b753b2537532713285b154b1b351b251b051
private theorem box21995_2_gram47_checked : box21995_2_gram47.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram45_right = true :=
  Tree.checkToFrom_close_eq box21995_2_gram47_run (by decide +kernel)

def box21995_2_gram45 : Tree 12 := .split 21 0x7385b460321021537532b690946032107385908321537532321098b321538053b351b051325021505310 1 11 (104414152237366) box21995_2_gram46 box21995_2_gram47
private theorem box21995_2_gram45_checked : box21995_2_gram45.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram43_right = true :=
  Tree.checkToFrom_split_eq box21995_2_gram45_run box21995_2_gram45_left_eq box21995_2_gram45_right_eq box21995_2_gram46_checked box21995_2_gram47_checked

def box21995_2_gram43 : Tree 12 := .split 0 0x0 0 5 (194106485619143) box21995_2_gram44 box21995_2_gram45
private theorem box21995_2_gram43_checked : box21995_2_gram43.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram35_right = true :=
  Tree.checkToFrom_split_eq box21995_2_gram43_run box21995_2_gram43_left_eq box21995_2_gram43_right_eq box21995_2_gram44_checked box21995_2_gram45_checked

def box21995_2_gram35 : Tree 12 := .split 0 0x0 1 11 (98503444083134) box21995_2_gram36 box21995_2_gram43
private theorem box21995_2_gram35_checked : box21995_2_gram35.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram27_right = true :=
  Tree.checkToFrom_split_eq box21995_2_gram35_run box21995_2_gram35_left_eq box21995_2_gram35_right_eq box21995_2_gram36_checked box21995_2_gram43_checked

def box21995_2_gram27 : Tree 12 := .split 0 0x0 0 5 (183316780378975) box21995_2_gram28 box21995_2_gram35
theorem box21995_2_gram27_checked : box21995_2_gram27.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram11_right = true :=
  Tree.checkToFrom_split_eq box21995_2_gram27_run box21995_2_gram27_left_eq box21995_2_gram27_right_eq box21995_2_gram28_checked box21995_2_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
