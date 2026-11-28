module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box15.Bounds

/-! # Gram checks for row 27758 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27758_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram13_right.bind (run row27758Orientation.signs 5 0x40818271819380434391))).map Grid.toRows)
private def box27758_15_gram27_run0 : Option (Grid 12) := box27758_15_gram27_run0Rows.map Grid.ofRows
private theorem box27758_15_gram27_run0_eq : (box27758_15_gram13_right.bind (run row27758Orientation.signs 5 0x40818271819380434391)) = box27758_15_gram27_run0 := by decide +kernel

private theorem box27758_15_gram27_run : box27758_15_gram13_right.bind (run row27758Orientation.signs 5 0x40818271819380434391) = box27758_15_gram27_run0 :=
  box27758_15_gram27_run0_eq

private def box27758_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram27_run0 0 0 4 6 (-143719492372235) false).map Grid.toRows)
private def box27758_15_gram27_left : Option (Grid 12) := box27758_15_gram27_leftRows.map Grid.ofRows
private theorem box27758_15_gram27_left_eq : splitChild? row27758Orientation.signs box27758_15_gram27_run0 0 0 4 6 (-143719492372235) false = box27758_15_gram27_left := by decide +kernel

private def box27758_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram27_run0 0 0 4 6 (-143719492372235) true).map Grid.toRows)
private def box27758_15_gram27_right : Option (Grid 12) := box27758_15_gram27_rightRows.map Grid.ofRows
private theorem box27758_15_gram27_right_eq : splitChild? row27758Orientation.signs box27758_15_gram27_run0 0 0 4 6 (-143719492372235) true = box27758_15_gram27_right := by decide +kernel

private theorem box27758_15_gram28_run : box27758_15_gram27_left.bind (run row27758Orientation.signs 0 0x0) = box27758_15_gram27_left :=
  run_from_zero row27758Orientation.signs 0 box27758_15_gram27_left

private def box27758_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram27_left 0 0 1 9 (190735248052028) false).map Grid.toRows)
private def box27758_15_gram28_left : Option (Grid 12) := box27758_15_gram28_leftRows.map Grid.ofRows
private theorem box27758_15_gram28_left_eq : splitChild? row27758Orientation.signs box27758_15_gram27_left 0 0 1 9 (190735248052028) false = box27758_15_gram28_left := by decide +kernel

private def box27758_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram27_left 0 0 1 9 (190735248052028) true).map Grid.toRows)
private def box27758_15_gram28_right : Option (Grid 12) := box27758_15_gram28_rightRows.map Grid.ofRows
private theorem box27758_15_gram28_right_eq : splitChild? row27758Orientation.signs box27758_15_gram27_left 0 0 1 9 (190735248052028) true = box27758_15_gram28_right := by decide +kernel

private def box27758_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram28_left.bind (run row27758Orientation.signs 32 0x41a5a185a184a84185baa485a154b563b671a451a8418541534185bab398b1a5b1a4b984a184a154b5634381b671a451534176218490b4802160b4a8b398b1a5b1a46094b984a184b083b56343814081b671a451b4a8b398b1a4b984a1848490b480b07270814081a8418741534180318490a465a1656594619481938093439195419031))).map Grid.toRows)
private def box27758_15_gram29_run0 : Option (Grid 12) := box27758_15_gram29_run0Rows.map Grid.ofRows
private theorem box27758_15_gram29_run0_eq : (box27758_15_gram28_left.bind (run row27758Orientation.signs 32 0x41a5a185a184a84185baa485a154b563b671a451a8418541534185bab398b1a5b1a4b984a184a154b5634381b671a451534176218490b4802160b4a8b398b1a5b1a46094b984a184b083b56343814081b671a451b4a8b398b1a4b984a1848490b480b07270814081a8418741534180318490a465a1656594619481938093439195419031)) = box27758_15_gram29_run0 := by decide +kernel

private def box27758_15_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram29_run0.bind (run row27758Orientation.signs 32 0x41a5a185a184a84185baa485a154b563b671a451a8418541534185bab398b1a5b1a4b984a184a154b5634381b671a451534176218490b4802160b4a8b398b1a5b1a46094))).map Grid.toRows)
private def box27758_15_gram29_run32 : Option (Grid 12) := box27758_15_gram29_run32Rows.map Grid.ofRows
private theorem box27758_15_gram29_run32_eq : (box27758_15_gram29_run0.bind (run row27758Orientation.signs 32 0x41a5a185a184a84185baa485a154b563b671a451a8418541534185bab398b1a5b1a4b984a184a154b5634381b671a451534176218490b4802160b4a8b398b1a5b1a46094)) = box27758_15_gram29_run32 := by decide +kernel

private def box27758_15_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram29_run32.bind (run row27758Orientation.signs 2 0x41a5a185))).map Grid.toRows)
private def box27758_15_gram29_run64 : Option (Grid 12) := box27758_15_gram29_run64Rows.map Grid.ofRows
private theorem box27758_15_gram29_run64_eq : (box27758_15_gram29_run32.bind (run row27758Orientation.signs 2 0x41a5a185)) = box27758_15_gram29_run64 := by decide +kernel

private theorem box27758_15_gram29_run : box27758_15_gram28_left.bind (run row27758Orientation.signs 66 0x41a5a185a184a84185baa485a154b563b671a451a8418541534185bab398b1a5b1a4b984a184a154b5634381b671a451534176218490b4802160b4a8b398b1a5b1a46094b984a184b083b56343814081b671a451b4a8b398b1a4b984a1848490b480b07270814081a8418741534180318490a465a1656594619481938093439195419031) = box27758_15_gram29_run64 :=
  run_from_eq row27758Orientation.signs 32 34 0x41a5a185a184a84185baa485a154b563b671a451a8418541534185bab398b1a5b1a4b984a184a154b5634381b671a451534176218490b4802160b4a8b398b1a5b1a46094b984a184b083b56343814081b671a451b4a8b398b1a4b984a1848490b480b07270814081a8418741534180318490a465a1656594619481938093439195419031 box27758_15_gram29_run0_eq (run_from_eq row27758Orientation.signs 32 2 0x41a5a185a184a84185baa485a154b563b671a451a8418541534185bab398b1a5b1a4b984a184a154b5634381b671a451534176218490b4802160b4a8b398b1a5b1a46094 box27758_15_gram29_run32_eq (box27758_15_gram29_run64_eq))

def box27758_15_gram29 : Tree 12 := .close 66 0x41a5a185a184a84185baa485a154b563b671a451a8418541534185bab398b1a5b1a4b984a184a154b5634381b671a451534176218490b4802160b4a8b398b1a5b1a46094b984a184b083b56343814081b671a451b4a8b398b1a4b984a1848490b480b07270814081a8418741534180318490a465a1656594619481938093439195419031
private theorem box27758_15_gram29_checked : box27758_15_gram29.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram28_left = true :=
  Tree.checkToFrom_close_eq box27758_15_gram29_run (by decide +kernel)

private def box27758_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram28_right.bind (run row27758Orientation.signs 32 0xb671b480b398b1a5b984b083b563b671b480534182303210b4a8b398b1a5b1a4b984a184b083b07243814281854170418490216082306120321060944081a8418031762184902160a465a165659461946094819395419031))).map Grid.toRows)
private def box27758_15_gram30_run0 : Option (Grid 12) := box27758_15_gram30_run0Rows.map Grid.ofRows
private theorem box27758_15_gram30_run0_eq : (box27758_15_gram28_right.bind (run row27758Orientation.signs 32 0xb671b480b398b1a5b984b083b563b671b480534182303210b4a8b398b1a5b1a4b984a184b083b07243814281854170418490216082306120321060944081a8418031762184902160a465a165659461946094819395419031)) = box27758_15_gram30_run0 := by decide +kernel

private def box27758_15_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram30_run0.bind (run row27758Orientation.signs 12 0xb671b480b398b1a5b984b083b563b671b480534182303210))).map Grid.toRows)
private def box27758_15_gram30_run32 : Option (Grid 12) := box27758_15_gram30_run32Rows.map Grid.ofRows
private theorem box27758_15_gram30_run32_eq : (box27758_15_gram30_run0.bind (run row27758Orientation.signs 12 0xb671b480b398b1a5b984b083b563b671b480534182303210)) = box27758_15_gram30_run32 := by decide +kernel

private theorem box27758_15_gram30_run : box27758_15_gram28_right.bind (run row27758Orientation.signs 44 0xb671b480b398b1a5b984b083b563b671b480534182303210b4a8b398b1a5b1a4b984a184b083b07243814281854170418490216082306120321060944081a8418031762184902160a465a165659461946094819395419031) = box27758_15_gram30_run32 :=
  run_from_eq row27758Orientation.signs 32 12 0xb671b480b398b1a5b984b083b563b671b480534182303210b4a8b398b1a5b1a4b984a184b083b07243814281854170418490216082306120321060944081a8418031762184902160a465a165659461946094819395419031 box27758_15_gram30_run0_eq (box27758_15_gram30_run32_eq)

private def box27758_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram30_run32 0 0 4 6 (-154716053251769) false).map Grid.toRows)
private def box27758_15_gram30_left : Option (Grid 12) := box27758_15_gram30_leftRows.map Grid.ofRows
private theorem box27758_15_gram30_left_eq : splitChild? row27758Orientation.signs box27758_15_gram30_run32 0 0 4 6 (-154716053251769) false = box27758_15_gram30_left := by decide +kernel

private def box27758_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram30_run32 0 0 4 6 (-154716053251769) true).map Grid.toRows)
private def box27758_15_gram30_right : Option (Grid 12) := box27758_15_gram30_rightRows.map Grid.ofRows
private theorem box27758_15_gram30_right_eq : splitChild? row27758Orientation.signs box27758_15_gram30_run32 0 0 4 6 (-154716053251769) true = box27758_15_gram30_right := by decide +kernel

private def box27758_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram30_left.bind (run row27758Orientation.signs 25 0x845185bab563b671b361b398b1a5b1a4b984a184b563b6715361a8416120b4a8b1a5a465a1657694659461946094b5636541))).map Grid.toRows)
private def box27758_15_gram31_run0 : Option (Grid 12) := box27758_15_gram31_run0Rows.map Grid.ofRows
private theorem box27758_15_gram31_run0_eq : (box27758_15_gram30_left.bind (run row27758Orientation.signs 25 0x845185bab563b671b361b398b1a5b1a4b984a184b563b6715361a8416120b4a8b1a5a465a1657694659461946094b5636541)) = box27758_15_gram31_run0 := by decide +kernel

private theorem box27758_15_gram31_run : box27758_15_gram30_left.bind (run row27758Orientation.signs 25 0x845185bab563b671b361b398b1a5b1a4b984a184b563b6715361a8416120b4a8b1a5a465a1657694659461946094b5636541) = box27758_15_gram31_run0 :=
  box27758_15_gram31_run0_eq

def box27758_15_gram31 : Tree 12 := .close 25 0x845185bab563b671b361b398b1a5b1a4b984a184b563b6715361a8416120b4a8b1a5a465a1657694659461946094b5636541
private theorem box27758_15_gram31_checked : box27758_15_gram31.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram30_left = true :=
  Tree.checkToFrom_close_eq box27758_15_gram31_run (by decide +kernel)

private def box27758_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram30_right.bind (run row27758Orientation.signs 32 0x845185bab563b671b398b1a5b1a4a184b563b671b980b480b398b1a5a485b1a4b984b083b563b082b67182618231b48021808640321085bab398b287b1a4b9848764b563b082b67182618231762160218790b48021803210b398b1a5b984b083b563b082b67182618231b48021803210b398b1a5b1a4b984b563b082b671826182317621218082303210b4a882613261a84121806120a16561946094826486414260))).map Grid.toRows)
private def box27758_15_gram32_run0 : Option (Grid 12) := box27758_15_gram32_run0Rows.map Grid.ofRows
private theorem box27758_15_gram32_run0_eq : (box27758_15_gram30_right.bind (run row27758Orientation.signs 32 0x845185bab563b671b398b1a5b1a4a184b563b671b980b480b398b1a5a485b1a4b984b083b563b082b67182618231b48021808640321085bab398b287b1a4b9848764b563b082b67182618231762160218790b48021803210b398b1a5b984b083b563b082b67182618231b48021803210b398b1a5b1a4b984b563b082b671826182317621218082303210b4a882613261a84121806120a16561946094826486414260)) = box27758_15_gram32_run0 := by decide +kernel

private def box27758_15_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram32_run0.bind (run row27758Orientation.signs 32 0x845185bab563b671b398b1a5b1a4a184b563b671b980b480b398b1a5a485b1a4b984b083b563b082b67182618231b48021808640321085bab398b287b1a4b9848764b563b082b67182618231762160218790b48021803210b398b1a5b984b083b563))).map Grid.toRows)
private def box27758_15_gram32_run32 : Option (Grid 12) := box27758_15_gram32_run32Rows.map Grid.ofRows
private theorem box27758_15_gram32_run32_eq : (box27758_15_gram32_run0.bind (run row27758Orientation.signs 32 0x845185bab563b671b398b1a5b1a4a184b563b671b980b480b398b1a5a485b1a4b984b083b563b082b67182618231b48021808640321085bab398b287b1a4b9848764b563b082b67182618231762160218790b48021803210b398b1a5b984b083b563)) = box27758_15_gram32_run32 := by decide +kernel

private def box27758_15_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram32_run32.bind (run row27758Orientation.signs 17 0x845185bab563b671b398b1a5b1a4a184b563b671b980b480b398b1a5a485b1a4b984))).map Grid.toRows)
private def box27758_15_gram32_run64 : Option (Grid 12) := box27758_15_gram32_run64Rows.map Grid.ofRows
private theorem box27758_15_gram32_run64_eq : (box27758_15_gram32_run32.bind (run row27758Orientation.signs 17 0x845185bab563b671b398b1a5b1a4a184b563b671b980b480b398b1a5a485b1a4b984)) = box27758_15_gram32_run64 := by decide +kernel

private theorem box27758_15_gram32_run : box27758_15_gram30_right.bind (run row27758Orientation.signs 81 0x845185bab563b671b398b1a5b1a4a184b563b671b980b480b398b1a5a485b1a4b984b083b563b082b67182618231b48021808640321085bab398b287b1a4b9848764b563b082b67182618231762160218790b48021803210b398b1a5b984b083b563b082b67182618231b48021803210b398b1a5b1a4b984b563b082b671826182317621218082303210b4a882613261a84121806120a16561946094826486414260) = box27758_15_gram32_run64 :=
  run_from_eq row27758Orientation.signs 32 49 0x845185bab563b671b398b1a5b1a4a184b563b671b980b480b398b1a5a485b1a4b984b083b563b082b67182618231b48021808640321085bab398b287b1a4b9848764b563b082b67182618231762160218790b48021803210b398b1a5b984b083b563b082b67182618231b48021803210b398b1a5b1a4b984b563b082b671826182317621218082303210b4a882613261a84121806120a16561946094826486414260 box27758_15_gram32_run0_eq (run_from_eq row27758Orientation.signs 32 17 0x845185bab563b671b398b1a5b1a4a184b563b671b980b480b398b1a5a485b1a4b984b083b563b082b67182618231b48021808640321085bab398b287b1a4b9848764b563b082b67182618231762160218790b48021803210b398b1a5b984b083b563 box27758_15_gram32_run32_eq (box27758_15_gram32_run64_eq))

def box27758_15_gram32 : Tree 12 := .close 81 0x845185bab563b671b398b1a5b1a4a184b563b671b980b480b398b1a5a485b1a4b984b083b563b082b67182618231b48021808640321085bab398b287b1a4b9848764b563b082b67182618231762160218790b48021803210b398b1a5b984b083b563b082b67182618231b48021803210b398b1a5b1a4b984b563b082b671826182317621218082303210b4a882613261a84121806120a16561946094826486414260
private theorem box27758_15_gram32_checked : box27758_15_gram32.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram30_right = true :=
  Tree.checkToFrom_close_eq box27758_15_gram32_run (by decide +kernel)

def box27758_15_gram30 : Tree 12 := .split 44 0xb671b480b398b1a5b984b083b563b671b480534182303210b4a8b398b1a5b1a4b984a184b083b07243814281854170418490216082306120321060944081a8418031762184902160a465a165659461946094819395419031 4 6 (-154716053251769) box27758_15_gram31 box27758_15_gram32
private theorem box27758_15_gram30_checked : box27758_15_gram30.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram28_right = true :=
  Tree.checkToFrom_split_eq box27758_15_gram30_run box27758_15_gram30_left_eq box27758_15_gram30_right_eq box27758_15_gram31_checked box27758_15_gram32_checked

def box27758_15_gram28 : Tree 12 := .split 0 0x0 1 9 (190735248052028) box27758_15_gram29 box27758_15_gram30
private theorem box27758_15_gram28_checked : box27758_15_gram28.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram27_left = true :=
  Tree.checkToFrom_split_eq box27758_15_gram28_run box27758_15_gram28_left_eq box27758_15_gram28_right_eq box27758_15_gram29_checked box27758_15_gram30_checked

private def box27758_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram27_right.bind (run row27758Orientation.signs 2 0xa0646094))).map Grid.toRows)
private def box27758_15_gram33_run0 : Option (Grid 12) := box27758_15_gram33_run0Rows.map Grid.ofRows
private theorem box27758_15_gram33_run0_eq : (box27758_15_gram27_right.bind (run row27758Orientation.signs 2 0xa0646094)) = box27758_15_gram33_run0 := by decide +kernel

private theorem box27758_15_gram33_run : box27758_15_gram27_right.bind (run row27758Orientation.signs 2 0xa0646094) = box27758_15_gram33_run0 :=
  box27758_15_gram33_run0_eq

private def box27758_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram33_run0 0 0 1 9 (190735248052028) false).map Grid.toRows)
private def box27758_15_gram33_left : Option (Grid 12) := box27758_15_gram33_leftRows.map Grid.ofRows
private theorem box27758_15_gram33_left_eq : splitChild? row27758Orientation.signs box27758_15_gram33_run0 0 0 1 9 (190735248052028) false = box27758_15_gram33_left := by decide +kernel

private def box27758_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram33_run0 0 0 1 9 (190735248052028) true).map Grid.toRows)
private def box27758_15_gram33_right : Option (Grid 12) := box27758_15_gram33_rightRows.map Grid.ofRows
private theorem box27758_15_gram33_right_eq : splitChild? row27758Orientation.signs box27758_15_gram33_run0 0 0 1 9 (190735248052028) true = box27758_15_gram33_right := by decide +kernel

private def box27758_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram33_left.bind (run row27758Orientation.signs 18 0x854153418490b3986094b984b08343814081849040818031849082648193809386439031))).map Grid.toRows)
private def box27758_15_gram34_run0 : Option (Grid 12) := box27758_15_gram34_run0Rows.map Grid.ofRows
private theorem box27758_15_gram34_run0_eq : (box27758_15_gram33_left.bind (run row27758Orientation.signs 18 0x854153418490b3986094b984b08343814081849040818031849082648193809386439031)) = box27758_15_gram34_run0 := by decide +kernel

private theorem box27758_15_gram34_run : box27758_15_gram33_left.bind (run row27758Orientation.signs 18 0x854153418490b3986094b984b08343814081849040818031849082648193809386439031) = box27758_15_gram34_run0 :=
  box27758_15_gram34_run0_eq

private def box27758_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram34_run0 0 0 4 6 (-132722931492701) false).map Grid.toRows)
private def box27758_15_gram34_left : Option (Grid 12) := box27758_15_gram34_leftRows.map Grid.ofRows
private theorem box27758_15_gram34_left_eq : splitChild? row27758Orientation.signs box27758_15_gram34_run0 0 0 4 6 (-132722931492701) false = box27758_15_gram34_left := by decide +kernel

private def box27758_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram34_run0 0 0 4 6 (-132722931492701) true).map Grid.toRows)
private def box27758_15_gram34_right : Option (Grid 12) := box27758_15_gram34_rightRows.map Grid.ofRows
private theorem box27758_15_gram34_right_eq : splitChild? row27758Orientation.signs box27758_15_gram34_run0 0 0 4 6 (-132722931492701) true = box27758_15_gram34_right := by decide +kernel

private def box27758_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram34_left.bind (run row27758Orientation.signs 32 0x41a5a185a184a84185baa485a154b563b671a8417621218085bab1a5a4857164b563b6718261a841823176212180321085bab398b1a5b984a1847164b563b671a4618261a84182317621b48021803210b1a5a1847164b563b0727081b671a461826187418231762121803210b1a5a184826132612180a465a165b164826186416541218061948264428142608640))).map Grid.toRows)
private def box27758_15_gram35_run0 : Option (Grid 12) := box27758_15_gram35_run0Rows.map Grid.ofRows
private theorem box27758_15_gram35_run0_eq : (box27758_15_gram34_left.bind (run row27758Orientation.signs 32 0x41a5a185a184a84185baa485a154b563b671a8417621218085bab1a5a4857164b563b6718261a841823176212180321085bab398b1a5b984a1847164b563b671a4618261a84182317621b48021803210b1a5a1847164b563b0727081b671a461826187418231762121803210b1a5a184826132612180a465a165b164826186416541218061948264428142608640)) = box27758_15_gram35_run0 := by decide +kernel

private def box27758_15_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram35_run0.bind (run row27758Orientation.signs 32 0x41a5a185a184a84185baa485a154b563b671a8417621218085bab1a5a4857164b563b6718261a841823176212180321085bab398b1a5b984a1847164b563b671a4618261a84182317621b4802180))).map Grid.toRows)
private def box27758_15_gram35_run32 : Option (Grid 12) := box27758_15_gram35_run32Rows.map Grid.ofRows
private theorem box27758_15_gram35_run32_eq : (box27758_15_gram35_run0.bind (run row27758Orientation.signs 32 0x41a5a185a184a84185baa485a154b563b671a8417621218085bab1a5a4857164b563b6718261a841823176212180321085bab398b1a5b984a1847164b563b671a4618261a84182317621b4802180)) = box27758_15_gram35_run32 := by decide +kernel

private def box27758_15_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram35_run32.bind (run row27758Orientation.signs 7 0x41a5a185a184a84185baa485a154))).map Grid.toRows)
private def box27758_15_gram35_run64 : Option (Grid 12) := box27758_15_gram35_run64Rows.map Grid.ofRows
private theorem box27758_15_gram35_run64_eq : (box27758_15_gram35_run32.bind (run row27758Orientation.signs 7 0x41a5a185a184a84185baa485a154)) = box27758_15_gram35_run64 := by decide +kernel

private theorem box27758_15_gram35_run : box27758_15_gram34_left.bind (run row27758Orientation.signs 71 0x41a5a185a184a84185baa485a154b563b671a8417621218085bab1a5a4857164b563b6718261a841823176212180321085bab398b1a5b984a1847164b563b671a4618261a84182317621b48021803210b1a5a1847164b563b0727081b671a461826187418231762121803210b1a5a184826132612180a465a165b164826186416541218061948264428142608640) = box27758_15_gram35_run64 :=
  run_from_eq row27758Orientation.signs 32 39 0x41a5a185a184a84185baa485a154b563b671a8417621218085bab1a5a4857164b563b6718261a841823176212180321085bab398b1a5b984a1847164b563b671a4618261a84182317621b48021803210b1a5a1847164b563b0727081b671a461826187418231762121803210b1a5a184826132612180a465a165b164826186416541218061948264428142608640 box27758_15_gram35_run0_eq (run_from_eq row27758Orientation.signs 32 7 0x41a5a185a184a84185baa485a154b563b671a8417621218085bab1a5a4857164b563b6718261a841823176212180321085bab398b1a5b984a1847164b563b671a4618261a84182317621b4802180 box27758_15_gram35_run32_eq (box27758_15_gram35_run64_eq))

def box27758_15_gram35 : Tree 12 := .close 71 0x41a5a185a184a84185baa485a154b563b671a8417621218085bab1a5a4857164b563b6718261a841823176212180321085bab398b1a5b984a1847164b563b671a4618261a84182317621b48021803210b1a5a1847164b563b0727081b671a461826187418231762121803210b1a5a184826132612180a465a165b164826186416541218061948264428142608640
private theorem box27758_15_gram35_checked : box27758_15_gram35.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram34_left = true :=
  Tree.checkToFrom_close_eq box27758_15_gram35_run (by decide +kernel)

private def box27758_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram34_right.bind (run row27758Orientation.signs 32 0xb083b072708182618741823121803210b398b9847164826182317621b480218032108261823121808261823132102180826182312180321082613261218082618641218061948264428142608640))).map Grid.toRows)
private def box27758_15_gram36_run0 : Option (Grid 12) := box27758_15_gram36_run0Rows.map Grid.ofRows
private theorem box27758_15_gram36_run0_eq : (box27758_15_gram34_right.bind (run row27758Orientation.signs 32 0xb083b072708182618741823121803210b398b9847164826182317621b480218032108261823121808261823132102180826182312180321082613261218082618641218061948264428142608640)) = box27758_15_gram36_run0 := by decide +kernel

private def box27758_15_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram36_run0.bind (run row27758Orientation.signs 7 0xb083b07270818261874182312180))).map Grid.toRows)
private def box27758_15_gram36_run32 : Option (Grid 12) := box27758_15_gram36_run32Rows.map Grid.ofRows
private theorem box27758_15_gram36_run32_eq : (box27758_15_gram36_run0.bind (run row27758Orientation.signs 7 0xb083b07270818261874182312180)) = box27758_15_gram36_run32 := by decide +kernel

private theorem box27758_15_gram36_run : box27758_15_gram34_right.bind (run row27758Orientation.signs 39 0xb083b072708182618741823121803210b398b9847164826182317621b480218032108261823121808261823132102180826182312180321082613261218082618641218061948264428142608640) = box27758_15_gram36_run32 :=
  run_from_eq row27758Orientation.signs 32 7 0xb083b072708182618741823121803210b398b9847164826182317621b480218032108261823121808261823132102180826182312180321082613261218082618641218061948264428142608640 box27758_15_gram36_run0_eq (box27758_15_gram36_run32_eq)

private def box27758_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram36_run32 0 0 1 9 (181253443253322) false).map Grid.toRows)
private def box27758_15_gram36_left : Option (Grid 12) := box27758_15_gram36_leftRows.map Grid.ofRows
private theorem box27758_15_gram36_left_eq : splitChild? row27758Orientation.signs box27758_15_gram36_run32 0 0 1 9 (181253443253322) false = box27758_15_gram36_left := by decide +kernel

private def box27758_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram36_run32 0 0 1 9 (181253443253322) true).map Grid.toRows)
private def box27758_15_gram36_right : Option (Grid 12) := box27758_15_gram36_rightRows.map Grid.ofRows
private theorem box27758_15_gram36_right_eq : splitChild? row27758Orientation.signs box27758_15_gram36_run32 0 0 1 9 (181253443253322) true = box27758_15_gram36_right := by decide +kernel

private def box27758_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram36_left.bind (run row27758Orientation.signs 32 0x908440818451849085bab5634081b671a861a841864153418031762184902180b398b1a5a465a16565946194b98471648193809343919541823190317621b48021803210))).map Grid.toRows)
private def box27758_15_gram37_run0 : Option (Grid 12) := box27758_15_gram37_run0Rows.map Grid.ofRows
private theorem box27758_15_gram37_run0_eq : (box27758_15_gram36_left.bind (run row27758Orientation.signs 32 0x908440818451849085bab5634081b671a861a841864153418031762184902180b398b1a5a465a16565946194b98471648193809343919541823190317621b48021803210)) = box27758_15_gram37_run0 := by decide +kernel

private def box27758_15_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram37_run0.bind (run row27758Orientation.signs 2 0x90844081))).map Grid.toRows)
private def box27758_15_gram37_run32 : Option (Grid 12) := box27758_15_gram37_run32Rows.map Grid.ofRows
private theorem box27758_15_gram37_run32_eq : (box27758_15_gram37_run0.bind (run row27758Orientation.signs 2 0x90844081)) = box27758_15_gram37_run32 := by decide +kernel

private theorem box27758_15_gram37_run : box27758_15_gram36_left.bind (run row27758Orientation.signs 34 0x908440818451849085bab5634081b671a861a841864153418031762184902180b398b1a5a465a16565946194b98471648193809343919541823190317621b48021803210) = box27758_15_gram37_run32 :=
  run_from_eq row27758Orientation.signs 32 2 0x908440818451849085bab5634081b671a861a841864153418031762184902180b398b1a5a465a16565946194b98471648193809343919541823190317621b48021803210 box27758_15_gram37_run0_eq (box27758_15_gram37_run32_eq)

def box27758_15_gram37 : Tree 12 := .close 34 0x908440818451849085bab5634081b671a861a841864153418031762184902180b398b1a5a465a16565946194b98471648193809343919541823190317621b48021803210
private theorem box27758_15_gram37_checked : box27758_15_gram37.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram36_left = true :=
  Tree.checkToFrom_close_eq box27758_15_gram37_run (by decide +kernel)

private def box27758_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram36_right.bind (run row27758Orientation.signs 23 0x81548451849085bab563b671a861a8418641534180317621b1a5a465a165659463946194b1848193439195419031))).map Grid.toRows)
private def box27758_15_gram38_run0 : Option (Grid 12) := box27758_15_gram38_run0Rows.map Grid.ofRows
private theorem box27758_15_gram38_run0_eq : (box27758_15_gram36_right.bind (run row27758Orientation.signs 23 0x81548451849085bab563b671a861a8418641534180317621b1a5a465a165659463946194b1848193439195419031)) = box27758_15_gram38_run0 := by decide +kernel

private theorem box27758_15_gram38_run : box27758_15_gram36_right.bind (run row27758Orientation.signs 23 0x81548451849085bab563b671a861a8418641534180317621b1a5a465a165659463946194b1848193439195419031) = box27758_15_gram38_run0 :=
  box27758_15_gram38_run0_eq

def box27758_15_gram38 : Tree 12 := .close 23 0x81548451849085bab563b671a861a8418641534180317621b1a5a465a165659463946194b1848193439195419031
private theorem box27758_15_gram38_checked : box27758_15_gram38.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram36_right = true :=
  Tree.checkToFrom_close_eq box27758_15_gram38_run (by decide +kernel)

def box27758_15_gram36 : Tree 12 := .split 39 0xb083b072708182618741823121803210b398b9847164826182317621b480218032108261823121808261823132102180826182312180321082613261218082618641218061948264428142608640 1 9 (181253443253322) box27758_15_gram37 box27758_15_gram38
private theorem box27758_15_gram36_checked : box27758_15_gram36.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram34_right = true :=
  Tree.checkToFrom_split_eq box27758_15_gram36_run box27758_15_gram36_left_eq box27758_15_gram36_right_eq box27758_15_gram37_checked box27758_15_gram38_checked

def box27758_15_gram34 : Tree 12 := .split 18 0x854153418490b3986094b984b08343814081849040818031849082648193809386439031 4 6 (-132722931492701) box27758_15_gram35 box27758_15_gram36
private theorem box27758_15_gram34_checked : box27758_15_gram34.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram33_left = true :=
  Tree.checkToFrom_split_eq box27758_15_gram34_run box27758_15_gram34_left_eq box27758_15_gram34_right_eq box27758_15_gram35_checked box27758_15_gram36_checked

private def box27758_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram33_right.bind (run row27758Orientation.signs 32 0xb398b984b083b08282618231b48021803210b398b287b984b08282618231b48021803210b083b0828261823121803210826182312180321082618231218032108261823121808230321082613261218082303210b398b984826153412180826443814281874185415041849042602160864060944081827180318490829061948193809395419031))).map Grid.toRows)
private def box27758_15_gram39_run0 : Option (Grid 12) := box27758_15_gram39_run0Rows.map Grid.ofRows
private theorem box27758_15_gram39_run0_eq : (box27758_15_gram33_right.bind (run row27758Orientation.signs 32 0xb398b984b083b08282618231b48021803210b398b287b984b08282618231b48021803210b083b0828261823121803210826182312180321082618231218032108261823121808230321082613261218082303210b398b984826153412180826443814281874185415041849042602160864060944081827180318490829061948193809395419031)) = box27758_15_gram39_run0 := by decide +kernel

private def box27758_15_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram39_run0.bind (run row27758Orientation.signs 32 0xb398b984b083b08282618231b48021803210b398b287b984b08282618231b48021803210b083b0828261823121803210826182312180321082618231218032108261823121808230))).map Grid.toRows)
private def box27758_15_gram39_run32 : Option (Grid 12) := box27758_15_gram39_run32Rows.map Grid.ofRows
private theorem box27758_15_gram39_run32_eq : (box27758_15_gram39_run0.bind (run row27758Orientation.signs 32 0xb398b984b083b08282618231b48021803210b398b287b984b08282618231b48021803210b083b0828261823121803210826182312180321082618231218032108261823121808230)) = box27758_15_gram39_run32 := by decide +kernel

private def box27758_15_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram39_run32.bind (run row27758Orientation.signs 4 0xb398b984b083b082))).map Grid.toRows)
private def box27758_15_gram39_run64 : Option (Grid 12) := box27758_15_gram39_run64Rows.map Grid.ofRows
private theorem box27758_15_gram39_run64_eq : (box27758_15_gram39_run32.bind (run row27758Orientation.signs 4 0xb398b984b083b082)) = box27758_15_gram39_run64 := by decide +kernel

private theorem box27758_15_gram39_run : box27758_15_gram33_right.bind (run row27758Orientation.signs 68 0xb398b984b083b08282618231b48021803210b398b287b984b08282618231b48021803210b083b0828261823121803210826182312180321082618231218032108261823121808230321082613261218082303210b398b984826153412180826443814281874185415041849042602160864060944081827180318490829061948193809395419031) = box27758_15_gram39_run64 :=
  run_from_eq row27758Orientation.signs 32 36 0xb398b984b083b08282618231b48021803210b398b287b984b08282618231b48021803210b083b0828261823121803210826182312180321082618231218032108261823121808230321082613261218082303210b398b984826153412180826443814281874185415041849042602160864060944081827180318490829061948193809395419031 box27758_15_gram39_run0_eq (run_from_eq row27758Orientation.signs 32 4 0xb398b984b083b08282618231b48021803210b398b287b984b08282618231b48021803210b083b0828261823121803210826182312180321082618231218032108261823121808230 box27758_15_gram39_run32_eq (box27758_15_gram39_run64_eq))

private def box27758_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram39_run64 0 0 4 6 (-132722931492701) false).map Grid.toRows)
private def box27758_15_gram39_left : Option (Grid 12) := box27758_15_gram39_leftRows.map Grid.ofRows
private theorem box27758_15_gram39_left_eq : splitChild? row27758Orientation.signs box27758_15_gram39_run64 0 0 4 6 (-132722931492701) false = box27758_15_gram39_left := by decide +kernel

private def box27758_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram39_run64 0 0 4 6 (-132722931492701) true).map Grid.toRows)
private def box27758_15_gram39_right : Option (Grid 12) := box27758_15_gram39_rightRows.map Grid.ofRows
private theorem box27758_15_gram39_right_eq : splitChild? row27758Orientation.signs box27758_15_gram39_run64 0 0 4 6 (-132722931492701) true = box27758_15_gram39_right := by decide +kernel

private def box27758_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram39_left.bind (run row27758Orientation.signs 32 0x9085809490845081845185bab593b980b398b083b08282618231b98021803210b398b0828261a8418231b9802180b984a184b083b082826186418231b48021803210b398a465a16565946194b984b083b08282618231b48021803210))).map Grid.toRows)
private def box27758_15_gram40_run0 : Option (Grid 12) := box27758_15_gram40_run0Rows.map Grid.ofRows
private theorem box27758_15_gram40_run0_eq : (box27758_15_gram39_left.bind (run row27758Orientation.signs 32 0x9085809490845081845185bab593b980b398b083b08282618231b98021803210b398b0828261a8418231b9802180b984a184b083b082826186418231b48021803210b398a465a16565946194b984b083b08282618231b48021803210)) = box27758_15_gram40_run0 := by decide +kernel

private def box27758_15_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram40_run0.bind (run row27758Orientation.signs 14 0x9085809490845081845185bab593b980b398b083b08282618231b980))).map Grid.toRows)
private def box27758_15_gram40_run32 : Option (Grid 12) := box27758_15_gram40_run32Rows.map Grid.ofRows
private theorem box27758_15_gram40_run32_eq : (box27758_15_gram40_run0.bind (run row27758Orientation.signs 14 0x9085809490845081845185bab593b980b398b083b08282618231b980)) = box27758_15_gram40_run32 := by decide +kernel

private theorem box27758_15_gram40_run : box27758_15_gram39_left.bind (run row27758Orientation.signs 46 0x9085809490845081845185bab593b980b398b083b08282618231b98021803210b398b0828261a8418231b9802180b984a184b083b082826186418231b48021803210b398a465a16565946194b984b083b08282618231b48021803210) = box27758_15_gram40_run32 :=
  run_from_eq row27758Orientation.signs 32 14 0x9085809490845081845185bab593b980b398b083b08282618231b98021803210b398b0828261a8418231b9802180b984a184b083b082826186418231b48021803210b398a465a16565946194b984b083b08282618231b48021803210 box27758_15_gram40_run0_eq (box27758_15_gram40_run32_eq)

def box27758_15_gram40 : Tree 12 := .close 46 0x9085809490845081845185bab593b980b398b083b08282618231b98021803210b398b0828261a8418231b9802180b984a184b083b082826186418231b48021803210b398a465a16565946194b984b083b08282618231b48021803210
private theorem box27758_15_gram40_checked : box27758_15_gram40.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram39_left = true :=
  Tree.checkToFrom_close_eq box27758_15_gram40_run (by decide +kernel)

private def box27758_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram39_right.bind (run row27758Orientation.signs 32 0x85baa841a485a453a34085baa0855084b5935081a321b9802180321085bab398b593b082a26182618231b98021803210b2878764b083b08282618231762121803210b398b2878764826182317621b9802180b984a084b083b0828261a351a84186418231b48021803210b398b287a465a16565946194b9848764b083b082826182317621b48021803210))).map Grid.toRows)
private def box27758_15_gram41_run0 : Option (Grid 12) := box27758_15_gram41_run0Rows.map Grid.ofRows
private theorem box27758_15_gram41_run0_eq : (box27758_15_gram39_right.bind (run row27758Orientation.signs 32 0x85baa841a485a453a34085baa0855084b5935081a321b9802180321085bab398b593b082a26182618231b98021803210b2878764b083b08282618231762121803210b398b2878764826182317621b9802180b984a084b083b0828261a351a84186418231b48021803210b398b287a465a16565946194b9848764b083b082826182317621b48021803210)) = box27758_15_gram41_run0 := by decide +kernel

private def box27758_15_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram41_run0.bind (run row27758Orientation.signs 32 0x85baa841a485a453a34085baa0855084b5935081a321b9802180321085bab398b593b082a26182618231b98021803210b2878764b083b08282618231762121803210b398b28787648261))).map Grid.toRows)
private def box27758_15_gram41_run32 : Option (Grid 12) := box27758_15_gram41_run32Rows.map Grid.ofRows
private theorem box27758_15_gram41_run32_eq : (box27758_15_gram41_run0.bind (run row27758Orientation.signs 32 0x85baa841a485a453a34085baa0855084b5935081a321b9802180321085bab398b593b082a26182618231b98021803210b2878764b083b08282618231762121803210b398b28787648261)) = box27758_15_gram41_run32 := by decide +kernel

private def box27758_15_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram41_run32.bind (run row27758Orientation.signs 5 0x85baa841a485a453a340))).map Grid.toRows)
private def box27758_15_gram41_run64 : Option (Grid 12) := box27758_15_gram41_run64Rows.map Grid.ofRows
private theorem box27758_15_gram41_run64_eq : (box27758_15_gram41_run32.bind (run row27758Orientation.signs 5 0x85baa841a485a453a340)) = box27758_15_gram41_run64 := by decide +kernel

private theorem box27758_15_gram41_run : box27758_15_gram39_right.bind (run row27758Orientation.signs 69 0x85baa841a485a453a34085baa0855084b5935081a321b9802180321085bab398b593b082a26182618231b98021803210b2878764b083b08282618231762121803210b398b2878764826182317621b9802180b984a084b083b0828261a351a84186418231b48021803210b398b287a465a16565946194b9848764b083b082826182317621b48021803210) = box27758_15_gram41_run64 :=
  run_from_eq row27758Orientation.signs 32 37 0x85baa841a485a453a34085baa0855084b5935081a321b9802180321085bab398b593b082a26182618231b98021803210b2878764b083b08282618231762121803210b398b2878764826182317621b9802180b984a084b083b0828261a351a84186418231b48021803210b398b287a465a16565946194b9848764b083b082826182317621b48021803210 box27758_15_gram41_run0_eq (run_from_eq row27758Orientation.signs 32 5 0x85baa841a485a453a34085baa0855084b5935081a321b9802180321085bab398b593b082a26182618231b98021803210b2878764b083b08282618231762121803210b398b28787648261 box27758_15_gram41_run32_eq (box27758_15_gram41_run64_eq))

def box27758_15_gram41 : Tree 12 := .close 69 0x85baa841a485a453a34085baa0855084b5935081a321b9802180321085bab398b593b082a26182618231b98021803210b2878764b083b08282618231762121803210b398b2878764826182317621b9802180b984a084b083b0828261a351a84186418231b48021803210b398b287a465a16565946194b9848764b083b082826182317621b48021803210
private theorem box27758_15_gram41_checked : box27758_15_gram41.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram39_right = true :=
  Tree.checkToFrom_close_eq box27758_15_gram41_run (by decide +kernel)

def box27758_15_gram39 : Tree 12 := .split 68 0xb398b984b083b08282618231b48021803210b398b287b984b08282618231b48021803210b083b0828261823121803210826182312180321082618231218032108261823121808230321082613261218082303210b398b984826153412180826443814281874185415041849042602160864060944081827180318490829061948193809395419031 4 6 (-132722931492701) box27758_15_gram40 box27758_15_gram41
private theorem box27758_15_gram39_checked : box27758_15_gram39.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram33_right = true :=
  Tree.checkToFrom_split_eq box27758_15_gram39_run box27758_15_gram39_left_eq box27758_15_gram39_right_eq box27758_15_gram40_checked box27758_15_gram41_checked

def box27758_15_gram33 : Tree 12 := .split 2 0xa0646094 1 9 (190735248052028) box27758_15_gram34 box27758_15_gram39
private theorem box27758_15_gram33_checked : box27758_15_gram33.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram27_right = true :=
  Tree.checkToFrom_split_eq box27758_15_gram33_run box27758_15_gram33_left_eq box27758_15_gram33_right_eq box27758_15_gram34_checked box27758_15_gram39_checked

def box27758_15_gram27 : Tree 12 := .split 5 0x40818271819380434391 4 6 (-143719492372235) box27758_15_gram28 box27758_15_gram33
theorem box27758_15_gram27_checked : box27758_15_gram27.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram13_right = true :=
  Tree.checkToFrom_split_eq box27758_15_gram27_run box27758_15_gram27_left_eq box27758_15_gram27_right_eq box27758_15_gram28_checked box27758_15_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
