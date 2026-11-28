module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box15.Bounds

/-! # Gram checks for row 23791 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23791_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram3_right.bind (run row23791Orientation.signs 30 0x738271826352605281326481826180615021213032106152605281328261502121303210615281328261213032108132826121303210615221303210))).map Grid.toRows)
private def box23791_15_gram25_run0 : Option (Grid 12) := box23791_15_gram25_run0Rows.map Grid.ofRows
private theorem box23791_15_gram25_run0_eq : (box23791_15_gram3_right.bind (run row23791Orientation.signs 30 0x738271826352605281326481826180615021213032106152605281328261502121303210615281328261213032108132826121303210615221303210)) = box23791_15_gram25_run0 := by decide +kernel

private theorem box23791_15_gram25_run : box23791_15_gram3_right.bind (run row23791Orientation.signs 30 0x738271826352605281326481826180615021213032106152605281328261502121303210615281328261213032108132826121303210615221303210) = box23791_15_gram25_run0 :=
  box23791_15_gram25_run0_eq

private def box23791_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram25_run0 0 0 0 7 (107347020337153) false).map Grid.toRows)
private def box23791_15_gram25_left : Option (Grid 12) := box23791_15_gram25_leftRows.map Grid.ofRows
private theorem box23791_15_gram25_left_eq : splitChild? row23791Orientation.signs box23791_15_gram25_run0 0 0 0 7 (107347020337153) false = box23791_15_gram25_left := by decide +kernel

private def box23791_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram25_run0 0 0 0 7 (107347020337153) true).map Grid.toRows)
private def box23791_15_gram25_right : Option (Grid 12) := box23791_15_gram25_rightRows.map Grid.ofRows
private theorem box23791_15_gram25_right_eq : splitChild? row23791Orientation.signs box23791_15_gram25_run0 0 0 0 7 (107347020337153) true = box23791_15_gram25_right := by decide +kernel

private def box23791_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram25_left.bind (run row23791Orientation.signs 2 0x73207120))).map Grid.toRows)
private def box23791_15_gram26_run0 : Option (Grid 12) := box23791_15_gram26_run0Rows.map Grid.ofRows
private theorem box23791_15_gram26_run0_eq : (box23791_15_gram25_left.bind (run row23791Orientation.signs 2 0x73207120)) = box23791_15_gram26_run0 := by decide +kernel

private theorem box23791_15_gram26_run : box23791_15_gram25_left.bind (run row23791Orientation.signs 2 0x73207120) = box23791_15_gram26_run0 :=
  box23791_15_gram26_run0_eq

private def box23791_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram26_run0 0 0 0 7 (97111850864543) false).map Grid.toRows)
private def box23791_15_gram26_left : Option (Grid 12) := box23791_15_gram26_leftRows.map Grid.ofRows
private theorem box23791_15_gram26_left_eq : splitChild? row23791Orientation.signs box23791_15_gram26_run0 0 0 0 7 (97111850864543) false = box23791_15_gram26_left := by decide +kernel

private def box23791_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram26_run0 0 0 0 7 (97111850864543) true).map Grid.toRows)
private def box23791_15_gram26_right : Option (Grid 12) := box23791_15_gram26_rightRows.map Grid.ofRows
private theorem box23791_15_gram26_right_eq : splitChild? row23791Orientation.signs box23791_15_gram26_run0 0 0 0 7 (97111850864543) true = box23791_15_gram26_right := by decide +kernel

private def box23791_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram26_left.bind (run row23791Orientation.signs 20 0xa396a376a671762073106310a697a176607276817180976076208710807260727681713087207310))).map Grid.toRows)
private def box23791_15_gram27_run0 : Option (Grid 12) := box23791_15_gram27_run0Rows.map Grid.ofRows
private theorem box23791_15_gram27_run0_eq : (box23791_15_gram26_left.bind (run row23791Orientation.signs 20 0xa396a376a671762073106310a697a176607276817180976076208710807260727681713087207310)) = box23791_15_gram27_run0 := by decide +kernel

private theorem box23791_15_gram27_run : box23791_15_gram26_left.bind (run row23791Orientation.signs 20 0xa396a376a671762073106310a697a176607276817180976076208710807260727681713087207310) = box23791_15_gram27_run0 :=
  box23791_15_gram27_run0_eq

def box23791_15_gram27 : Tree 12 := .close 20 0xa396a376a671762073106310a697a176607276817180976076208710807260727681713087207310
private theorem box23791_15_gram27_checked : box23791_15_gram27.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram26_left = true :=
  Tree.checkToFrom_close_eq box23791_15_gram27_run (by decide +kernel)

private theorem box23791_15_gram28_run : box23791_15_gram26_right.bind (run row23791Orientation.signs 0 0x0) = box23791_15_gram26_right :=
  run_from_zero row23791Orientation.signs 0 box23791_15_gram26_right

private def box23791_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram26_right 0 0 1 2 (98583023166304) false).map Grid.toRows)
private def box23791_15_gram28_left : Option (Grid 12) := box23791_15_gram28_leftRows.map Grid.ofRows
private theorem box23791_15_gram28_left_eq : splitChild? row23791Orientation.signs box23791_15_gram26_right 0 0 1 2 (98583023166304) false = box23791_15_gram28_left := by decide +kernel

private def box23791_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram26_right 0 0 1 2 (98583023166304) true).map Grid.toRows)
private def box23791_15_gram28_right : Option (Grid 12) := box23791_15_gram28_rightRows.map Grid.ofRows
private theorem box23791_15_gram28_right_eq : splitChild? row23791Orientation.signs box23791_15_gram26_right 0 0 1 2 (98583023166304) true = box23791_15_gram28_right := by decide +kernel

private def box23791_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram28_left.bind (run row23791Orientation.signs 32 0xa096a6719031a69091a7a6979186a176a07676819760a6979083a07281327681a07182618061976076209083986371826352615260528132768182615321502171203210))).map Grid.toRows)
private def box23791_15_gram29_run0 : Option (Grid 12) := box23791_15_gram29_run0Rows.map Grid.ofRows
private theorem box23791_15_gram29_run0_eq : (box23791_15_gram28_left.bind (run row23791Orientation.signs 32 0xa096a6719031a69091a7a6979186a176a07676819760a6979083a07281327681a07182618061976076209083986371826352615260528132768182615321502171203210)) = box23791_15_gram29_run0 := by decide +kernel

private def box23791_15_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram29_run0.bind (run row23791Orientation.signs 2 0xa096a671))).map Grid.toRows)
private def box23791_15_gram29_run32 : Option (Grid 12) := box23791_15_gram29_run32Rows.map Grid.ofRows
private theorem box23791_15_gram29_run32_eq : (box23791_15_gram29_run0.bind (run row23791Orientation.signs 2 0xa096a671)) = box23791_15_gram29_run32 := by decide +kernel

private theorem box23791_15_gram29_run : box23791_15_gram28_left.bind (run row23791Orientation.signs 34 0xa096a6719031a69091a7a6979186a176a07676819760a6979083a07281327681a07182618061976076209083986371826352615260528132768182615321502171203210) = box23791_15_gram29_run32 :=
  run_from_eq row23791Orientation.signs 32 2 0xa096a6719031a69091a7a6979186a176a07676819760a6979083a07281327681a07182618061976076209083986371826352615260528132768182615321502171203210 box23791_15_gram29_run0_eq (box23791_15_gram29_run32_eq)

def box23791_15_gram29 : Tree 12 := .close 34 0xa096a6719031a69091a7a6979186a176a07676819760a6979083a07281327681a07182618061976076209083986371826352615260528132768182615321502171203210
private theorem box23791_15_gram29_checked : box23791_15_gram29.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram28_left = true :=
  Tree.checkToFrom_close_eq box23791_15_gram29_run (by decide +kernel)

private def box23791_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram28_right.bind (run row23791Orientation.signs 27 0xa671a690a697a176a0769083a6927182a0727681a071806176207120a297928398639753635261526052753253215021213073203210))).map Grid.toRows)
private def box23791_15_gram30_run0 : Option (Grid 12) := box23791_15_gram30_run0Rows.map Grid.ofRows
private theorem box23791_15_gram30_run0_eq : (box23791_15_gram28_right.bind (run row23791Orientation.signs 27 0xa671a690a697a176a0769083a6927182a0727681a071806176207120a297928398639753635261526052753253215021213073203210)) = box23791_15_gram30_run0 := by decide +kernel

private theorem box23791_15_gram30_run : box23791_15_gram28_right.bind (run row23791Orientation.signs 27 0xa671a690a697a176a0769083a6927182a0727681a071806176207120a297928398639753635261526052753253215021213073203210) = box23791_15_gram30_run0 :=
  box23791_15_gram30_run0_eq

def box23791_15_gram30 : Tree 12 := .close 27 0xa671a690a697a176a0769083a6927182a0727681a071806176207120a297928398639753635261526052753253215021213073203210
private theorem box23791_15_gram30_checked : box23791_15_gram30.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram28_right = true :=
  Tree.checkToFrom_close_eq box23791_15_gram30_run (by decide +kernel)

def box23791_15_gram28 : Tree 12 := .split 0 0x0 1 2 (98583023166304) box23791_15_gram29 box23791_15_gram30
private theorem box23791_15_gram28_checked : box23791_15_gram28.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram26_right = true :=
  Tree.checkToFrom_split_eq box23791_15_gram28_run box23791_15_gram28_left_eq box23791_15_gram28_right_eq box23791_15_gram29_checked box23791_15_gram30_checked

def box23791_15_gram26 : Tree 12 := .split 2 0x73207120 0 7 (97111850864543) box23791_15_gram27 box23791_15_gram28
private theorem box23791_15_gram26_checked : box23791_15_gram26.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram25_left = true :=
  Tree.checkToFrom_split_eq box23791_15_gram26_run box23791_15_gram26_left_eq box23791_15_gram26_right_eq box23791_15_gram27_checked box23791_15_gram28_checked

private theorem box23791_15_gram31_run : box23791_15_gram25_right.bind (run row23791Orientation.signs 0 0x0) = box23791_15_gram25_right :=
  run_from_zero row23791Orientation.signs 0 box23791_15_gram25_right

private def box23791_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram25_right 0 0 0 7 (117582189809763) false).map Grid.toRows)
private def box23791_15_gram31_left : Option (Grid 12) := box23791_15_gram31_leftRows.map Grid.ofRows
private theorem box23791_15_gram31_left_eq : splitChild? row23791Orientation.signs box23791_15_gram25_right 0 0 0 7 (117582189809763) false = box23791_15_gram31_left := by decide +kernel

private def box23791_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram25_right 0 0 0 7 (117582189809763) true).map Grid.toRows)
private def box23791_15_gram31_right : Option (Grid 12) := box23791_15_gram31_rightRows.map Grid.ofRows
private theorem box23791_15_gram31_right_eq : splitChild? row23791Orientation.signs box23791_15_gram25_right 0 0 0 7 (117582189809763) true = box23791_15_gram31_right := by decide +kernel

private theorem box23791_15_gram32_run : box23791_15_gram31_left.bind (run row23791Orientation.signs 0 0x0) = box23791_15_gram31_left :=
  run_from_zero row23791Orientation.signs 0 box23791_15_gram31_left

private def box23791_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram31_left 0 0 1 2 (98583023166304) false).map Grid.toRows)
private def box23791_15_gram32_left : Option (Grid 12) := box23791_15_gram32_leftRows.map Grid.ofRows
private theorem box23791_15_gram32_left_eq : splitChild? row23791Orientation.signs box23791_15_gram31_left 0 0 1 2 (98583023166304) false = box23791_15_gram32_left := by decide +kernel

private def box23791_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram31_left 0 0 1 2 (98583023166304) true).map Grid.toRows)
private def box23791_15_gram32_right : Option (Grid 12) := box23791_15_gram32_rightRows.map Grid.ofRows
private theorem box23791_15_gram32_right_eq : splitChild? row23791Orientation.signs box23791_15_gram31_left 0 0 1 2 (98583023166304) true = box23791_15_gram32_right := by decide +kernel

private def box23791_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram32_left.bind (run row23791Orientation.signs 22 0x9083743243214281813282618061425181325481438185618261986363526152605281325321502173203210))).map Grid.toRows)
private def box23791_15_gram33_run0 : Option (Grid 12) := box23791_15_gram33_run0Rows.map Grid.ofRows
private theorem box23791_15_gram33_run0_eq : (box23791_15_gram32_left.bind (run row23791Orientation.signs 22 0x9083743243214281813282618061425181325481438185618261986363526152605281325321502173203210)) = box23791_15_gram33_run0 := by decide +kernel

private theorem box23791_15_gram33_run : box23791_15_gram32_left.bind (run row23791Orientation.signs 22 0x9083743243214281813282618061425181325481438185618261986363526152605281325321502173203210) = box23791_15_gram33_run0 :=
  box23791_15_gram33_run0_eq

private def box23791_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram33_run0 0 0 0 7 (112464605073458) false).map Grid.toRows)
private def box23791_15_gram33_left : Option (Grid 12) := box23791_15_gram33_leftRows.map Grid.ofRows
private theorem box23791_15_gram33_left_eq : splitChild? row23791Orientation.signs box23791_15_gram33_run0 0 0 0 7 (112464605073458) false = box23791_15_gram33_left := by decide +kernel

private def box23791_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram33_run0 0 0 0 7 (112464605073458) true).map Grid.toRows)
private def box23791_15_gram33_right : Option (Grid 12) := box23791_15_gram33_rightRows.map Grid.ofRows
private theorem box23791_15_gram33_right_eq : splitChild? row23791Orientation.signs box23791_15_gram33_run0 0 0 0 7 (112464605073458) true = box23791_15_gram33_right := by decide +kernel

private def box23791_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram33_left.bind (run row23791Orientation.signs 20 0xa096a076a693a671a071a176a375a541a697a1769760a69754737532768143717321976076207120))).map Grid.toRows)
private def box23791_15_gram34_run0 : Option (Grid 12) := box23791_15_gram34_run0Rows.map Grid.ofRows
private theorem box23791_15_gram34_run0_eq : (box23791_15_gram33_left.bind (run row23791Orientation.signs 20 0xa096a076a693a671a071a176a375a541a697a1769760a69754737532768143717321976076207120)) = box23791_15_gram34_run0 := by decide +kernel

private theorem box23791_15_gram34_run : box23791_15_gram33_left.bind (run row23791Orientation.signs 20 0xa096a076a693a671a071a176a375a541a697a1769760a69754737532768143717321976076207120) = box23791_15_gram34_run0 :=
  box23791_15_gram34_run0_eq

def box23791_15_gram34 : Tree 12 := .close 20 0xa096a076a693a671a071a176a375a541a697a1769760a69754737532768143717321976076207120
private theorem box23791_15_gram34_checked : box23791_15_gram34.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram33_left = true :=
  Tree.checkToFrom_close_eq box23791_15_gram34_run (by decide +kernel)

private def box23791_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram33_right.bind (run row23791Orientation.signs 28 0xa671a690a160a076a061a690a176a076a693a375a071a541a176a693a375a541a17654717451a69754737532437173219760762073207120))).map Grid.toRows)
private def box23791_15_gram35_run0 : Option (Grid 12) := box23791_15_gram35_run0Rows.map Grid.ofRows
private theorem box23791_15_gram35_run0_eq : (box23791_15_gram33_right.bind (run row23791Orientation.signs 28 0xa671a690a160a076a061a690a176a076a693a375a071a541a176a693a375a541a17654717451a69754737532437173219760762073207120)) = box23791_15_gram35_run0 := by decide +kernel

private theorem box23791_15_gram35_run : box23791_15_gram33_right.bind (run row23791Orientation.signs 28 0xa671a690a160a076a061a690a176a076a693a375a071a541a176a693a375a541a17654717451a69754737532437173219760762073207120) = box23791_15_gram35_run0 :=
  box23791_15_gram35_run0_eq

def box23791_15_gram35 : Tree 12 := .close 28 0xa671a690a160a076a061a690a176a076a693a375a071a541a176a693a375a541a17654717451a69754737532437173219760762073207120
private theorem box23791_15_gram35_checked : box23791_15_gram35.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram33_right = true :=
  Tree.checkToFrom_close_eq box23791_15_gram35_run (by decide +kernel)

def box23791_15_gram33 : Tree 12 := .split 22 0x9083743243214281813282618061425181325481438185618261986363526152605281325321502173203210 0 7 (112464605073458) box23791_15_gram34 box23791_15_gram35
private theorem box23791_15_gram33_checked : box23791_15_gram33.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram32_left = true :=
  Tree.checkToFrom_split_eq box23791_15_gram33_run box23791_15_gram33_left_eq box23791_15_gram33_right_eq box23791_15_gram34_checked box23791_15_gram35_checked

private def box23791_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram32_right.bind (run row23791Orientation.signs 32 0xa680a870a670a830a076a395a875a37575328032a3918761a5618561a061a541a890a690549076207120321094a791a7a697a19795869186a176a076908398639753a6927182a07291626352615260527681a07182618061745192317321532150212130762071203210a2979586918692839863975371826352615260528532753281325481826185217321532150212130732071203210))).map Grid.toRows)
private def box23791_15_gram36_run0 : Option (Grid 12) := box23791_15_gram36_run0Rows.map Grid.ofRows
private theorem box23791_15_gram36_run0_eq : (box23791_15_gram32_right.bind (run row23791Orientation.signs 32 0xa680a870a670a830a076a395a875a37575328032a3918761a5618561a061a541a890a690549076207120321094a791a7a697a19795869186a176a076908398639753a6927182a07291626352615260527681a07182618061745192317321532150212130762071203210a2979586918692839863975371826352615260528532753281325481826185217321532150212130732071203210)) = box23791_15_gram36_run0 := by decide +kernel

private def box23791_15_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram36_run0.bind (run row23791Orientation.signs 32 0xa680a870a670a830a076a395a875a37575328032a3918761a5618561a061a541a890a690549076207120321094a791a7a697a19795869186a176a076908398639753a6927182a07291626352615260527681a07182618061))).map Grid.toRows)
private def box23791_15_gram36_run32 : Option (Grid 12) := box23791_15_gram36_run32Rows.map Grid.ofRows
private theorem box23791_15_gram36_run32_eq : (box23791_15_gram36_run0.bind (run row23791Orientation.signs 32 0xa680a870a670a830a076a395a875a37575328032a3918761a5618561a061a541a890a690549076207120321094a791a7a697a19795869186a176a076908398639753a6927182a07291626352615260527681a07182618061)) = box23791_15_gram36_run32 := by decide +kernel

private def box23791_15_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram36_run32.bind (run row23791Orientation.signs 12 0xa680a870a670a830a076a395a875a37575328032a3918761))).map Grid.toRows)
private def box23791_15_gram36_run64 : Option (Grid 12) := box23791_15_gram36_run64Rows.map Grid.ofRows
private theorem box23791_15_gram36_run64_eq : (box23791_15_gram36_run32.bind (run row23791Orientation.signs 12 0xa680a870a670a830a076a395a875a37575328032a3918761)) = box23791_15_gram36_run64 := by decide +kernel

private theorem box23791_15_gram36_run : box23791_15_gram32_right.bind (run row23791Orientation.signs 76 0xa680a870a670a830a076a395a875a37575328032a3918761a5618561a061a541a890a690549076207120321094a791a7a697a19795869186a176a076908398639753a6927182a07291626352615260527681a07182618061745192317321532150212130762071203210a2979586918692839863975371826352615260528532753281325481826185217321532150212130732071203210) = box23791_15_gram36_run64 :=
  run_from_eq row23791Orientation.signs 32 44 0xa680a870a670a830a076a395a875a37575328032a3918761a5618561a061a541a890a690549076207120321094a791a7a697a19795869186a176a076908398639753a6927182a07291626352615260527681a07182618061745192317321532150212130762071203210a2979586918692839863975371826352615260528532753281325481826185217321532150212130732071203210 box23791_15_gram36_run0_eq (run_from_eq row23791Orientation.signs 32 12 0xa680a870a670a830a076a395a875a37575328032a3918761a5618561a061a541a890a690549076207120321094a791a7a697a19795869186a176a076908398639753a6927182a07291626352615260527681a07182618061 box23791_15_gram36_run32_eq (box23791_15_gram36_run64_eq))

def box23791_15_gram36 : Tree 12 := .close 76 0xa680a870a670a830a076a395a875a37575328032a3918761a5618561a061a541a890a690549076207120321094a791a7a697a19795869186a176a076908398639753a6927182a07291626352615260527681a07182618061745192317321532150212130762071203210a2979586918692839863975371826352615260528532753281325481826185217321532150212130732071203210
private theorem box23791_15_gram36_checked : box23791_15_gram36.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram32_right = true :=
  Tree.checkToFrom_close_eq box23791_15_gram36_run (by decide +kernel)

def box23791_15_gram32 : Tree 12 := .split 0 0x0 1 2 (98583023166304) box23791_15_gram33 box23791_15_gram36
private theorem box23791_15_gram32_checked : box23791_15_gram32.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram31_left = true :=
  Tree.checkToFrom_split_eq box23791_15_gram32_run box23791_15_gram32_left_eq box23791_15_gram32_right_eq box23791_15_gram33_checked box23791_15_gram36_checked

private theorem box23791_15_gram37_run : box23791_15_gram31_right.bind (run row23791Orientation.signs 0 0x0) = box23791_15_gram31_right :=
  run_from_zero row23791Orientation.signs 0 box23791_15_gram31_right

private def box23791_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram31_right 0 0 1 2 (98583023166304) false).map Grid.toRows)
private def box23791_15_gram37_left : Option (Grid 12) := box23791_15_gram37_leftRows.map Grid.ofRows
private theorem box23791_15_gram37_left_eq : splitChild? row23791Orientation.signs box23791_15_gram31_right 0 0 1 2 (98583023166304) false = box23791_15_gram37_left := by decide +kernel

private def box23791_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram31_right 0 0 1 2 (98583023166304) true).map Grid.toRows)
private def box23791_15_gram37_right : Option (Grid 12) := box23791_15_gram37_rightRows.map Grid.ofRows
private theorem box23791_15_gram37_right_eq : splitChild? row23791Orientation.signs box23791_15_gram31_right 0 0 1 2 (98583023166304) true = box23791_15_gram37_right := by decide +kernel

private def box23791_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram37_left.bind (run row23791Orientation.signs 32 0x43219283b18281324261647182617451649094a7908397538132548184718261806174519586853281325481438182618532813282617620b28798636352615260527532813282618721732153215021732071203210))).map Grid.toRows)
private def box23791_15_gram38_run0 : Option (Grid 12) := box23791_15_gram38_run0Rows.map Grid.ofRows
private theorem box23791_15_gram38_run0_eq : (box23791_15_gram37_left.bind (run row23791Orientation.signs 32 0x43219283b18281324261647182617451649094a7908397538132548184718261806174519586853281325481438182618532813282617620b28798636352615260527532813282618721732153215021732071203210)) = box23791_15_gram38_run0 := by decide +kernel

private def box23791_15_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram38_run0.bind (run row23791Orientation.signs 11 0x43219283b18281324261647182617451649094a79083))).map Grid.toRows)
private def box23791_15_gram38_run32 : Option (Grid 12) := box23791_15_gram38_run32Rows.map Grid.ofRows
private theorem box23791_15_gram38_run32_eq : (box23791_15_gram38_run0.bind (run row23791Orientation.signs 11 0x43219283b18281324261647182617451649094a79083)) = box23791_15_gram38_run32 := by decide +kernel

private theorem box23791_15_gram38_run : box23791_15_gram37_left.bind (run row23791Orientation.signs 43 0x43219283b18281324261647182617451649094a7908397538132548184718261806174519586853281325481438182618532813282617620b28798636352615260527532813282618721732153215021732071203210) = box23791_15_gram38_run32 :=
  run_from_eq row23791Orientation.signs 32 11 0x43219283b18281324261647182617451649094a7908397538132548184718261806174519586853281325481438182618532813282617620b28798636352615260527532813282618721732153215021732071203210 box23791_15_gram38_run0_eq (box23791_15_gram38_run32_eq)

private def box23791_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram38_run32 0 0 0 7 (122699774546068) false).map Grid.toRows)
private def box23791_15_gram38_left : Option (Grid 12) := box23791_15_gram38_leftRows.map Grid.ofRows
private theorem box23791_15_gram38_left_eq : splitChild? row23791Orientation.signs box23791_15_gram38_run32 0 0 0 7 (122699774546068) false = box23791_15_gram38_left := by decide +kernel

private def box23791_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram38_run32 0 0 0 7 (122699774546068) true).map Grid.toRows)
private def box23791_15_gram38_right : Option (Grid 12) := box23791_15_gram38_rightRows.map Grid.ofRows
private theorem box23791_15_gram38_right_eq : splitChild? row23791Orientation.signs box23791_15_gram38_run32 0 0 0 7 (122699774546068) true = box23791_15_gram38_right := by decide +kernel

private def box23791_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram38_left.bind (run row23791Orientation.signs 5 0xa297a176976076207120))).map Grid.toRows)
private def box23791_15_gram39_run0 : Option (Grid 12) := box23791_15_gram39_run0Rows.map Grid.ofRows
private theorem box23791_15_gram39_run0_eq : (box23791_15_gram38_left.bind (run row23791Orientation.signs 5 0xa297a176976076207120)) = box23791_15_gram39_run0 := by decide +kernel

private theorem box23791_15_gram39_run : box23791_15_gram38_left.bind (run row23791Orientation.signs 5 0xa297a176976076207120) = box23791_15_gram39_run0 :=
  box23791_15_gram39_run0_eq

private def box23791_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram39_run0 0 0 1 2 (94002679785442) false).map Grid.toRows)
private def box23791_15_gram39_left : Option (Grid 12) := box23791_15_gram39_leftRows.map Grid.ofRows
private theorem box23791_15_gram39_left_eq : splitChild? row23791Orientation.signs box23791_15_gram39_run0 0 0 1 2 (94002679785442) false = box23791_15_gram39_left := by decide +kernel

private def box23791_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram39_run0 0 0 1 2 (94002679785442) true).map Grid.toRows)
private def box23791_15_gram39_right : Option (Grid 12) := box23791_15_gram39_rightRows.map Grid.ofRows
private theorem box23791_15_gram39_right_eq : splitChild? row23791Orientation.signs box23791_15_gram39_run0 0 0 1 2 (94002679785442) true = box23791_15_gram39_right := by decide +kernel

private def box23791_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram39_left.bind (run row23791Orientation.signs 13 0xa287a896a296928398636352a671826187217621632171203210))).map Grid.toRows)
private def box23791_15_gram40_run0 : Option (Grid 12) := box23791_15_gram40_run0Rows.map Grid.ofRows
private theorem box23791_15_gram40_run0_eq : (box23791_15_gram39_left.bind (run row23791Orientation.signs 13 0xa287a896a296928398636352a671826187217621632171203210)) = box23791_15_gram40_run0 := by decide +kernel

private theorem box23791_15_gram40_run : box23791_15_gram39_left.bind (run row23791Orientation.signs 13 0xa287a896a296928398636352a671826187217621632171203210) = box23791_15_gram40_run0 :=
  box23791_15_gram40_run0_eq

def box23791_15_gram40 : Tree 12 := .close 13 0xa287a896a296928398636352a671826187217621632171203210
private theorem box23791_15_gram40_checked : box23791_15_gram40.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram39_left = true :=
  Tree.checkToFrom_close_eq box23791_15_gram40_run (by decide +kernel)

private def box23791_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram39_right.bind (run row23791Orientation.signs 12 0xa287a896a296928398636352a67182618721762171203210))).map Grid.toRows)
private def box23791_15_gram41_run0 : Option (Grid 12) := box23791_15_gram41_run0Rows.map Grid.ofRows
private theorem box23791_15_gram41_run0_eq : (box23791_15_gram39_right.bind (run row23791Orientation.signs 12 0xa287a896a296928398636352a67182618721762171203210)) = box23791_15_gram41_run0 := by decide +kernel

private theorem box23791_15_gram41_run : box23791_15_gram39_right.bind (run row23791Orientation.signs 12 0xa287a896a296928398636352a67182618721762171203210) = box23791_15_gram41_run0 :=
  box23791_15_gram41_run0_eq

def box23791_15_gram41 : Tree 12 := .close 12 0xa287a896a296928398636352a67182618721762171203210
private theorem box23791_15_gram41_checked : box23791_15_gram41.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram39_right = true :=
  Tree.checkToFrom_close_eq box23791_15_gram41_run (by decide +kernel)

def box23791_15_gram39 : Tree 12 := .split 5 0xa297a176976076207120 1 2 (94002679785442) box23791_15_gram40 box23791_15_gram41
private theorem box23791_15_gram39_checked : box23791_15_gram39.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram38_left = true :=
  Tree.checkToFrom_split_eq box23791_15_gram39_run box23791_15_gram39_left_eq box23791_15_gram39_right_eq box23791_15_gram40_checked box23791_15_gram41_checked

private def box23791_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram38_right.bind (run row23791Orientation.signs 32 0x8241427074a994a7948697a4946384b243b2b38274326481428143717461406194a7b273427384b243b2b38264814281b27384b2b3824251b273b38284325432437174514251b2734273b382543243717451b2734273b38254324371745142515473b27342739753b382753264714371b27174517321762073207120))).map Grid.toRows)
private def box23791_15_gram42_run0 : Option (Grid 12) := box23791_15_gram42_run0Rows.map Grid.ofRows
private theorem box23791_15_gram42_run0_eq : (box23791_15_gram38_right.bind (run row23791Orientation.signs 32 0x8241427074a994a7948697a4946384b243b2b38274326481428143717461406194a7b273427384b243b2b38264814281b27384b2b3824251b273b38284325432437174514251b2734273b382543243717451b2734273b38254324371745142515473b27342739753b382753264714371b27174517321762073207120)) = box23791_15_gram42_run0 := by decide +kernel

private def box23791_15_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram42_run0.bind (run row23791Orientation.signs 30 0x8241427074a994a7948697a4946384b243b2b38274326481428143717461406194a7b273427384b243b2b38264814281b27384b2b3824251b273b382))).map Grid.toRows)
private def box23791_15_gram42_run32 : Option (Grid 12) := box23791_15_gram42_run32Rows.map Grid.ofRows
private theorem box23791_15_gram42_run32_eq : (box23791_15_gram42_run0.bind (run row23791Orientation.signs 30 0x8241427074a994a7948697a4946384b243b2b38274326481428143717461406194a7b273427384b243b2b38264814281b27384b2b3824251b273b382)) = box23791_15_gram42_run32 := by decide +kernel

private theorem box23791_15_gram42_run : box23791_15_gram38_right.bind (run row23791Orientation.signs 62 0x8241427074a994a7948697a4946384b243b2b38274326481428143717461406194a7b273427384b243b2b38264814281b27384b2b3824251b273b38284325432437174514251b2734273b382543243717451b2734273b38254324371745142515473b27342739753b382753264714371b27174517321762073207120) = box23791_15_gram42_run32 :=
  run_from_eq row23791Orientation.signs 32 30 0x8241427074a994a7948697a4946384b243b2b38274326481428143717461406194a7b273427384b243b2b38264814281b27384b2b3824251b273b38284325432437174514251b2734273b382543243717451b2734273b38254324371745142515473b27342739753b382753264714371b27174517321762073207120 box23791_15_gram42_run0_eq (box23791_15_gram42_run32_eq)

def box23791_15_gram42 : Tree 12 := .close 62 0x8241427074a994a7948697a4946384b243b2b38274326481428143717461406194a7b273427384b243b2b38264814281b27384b2b3824251b273b38284325432437174514251b2734273b382543243717451b2734273b38254324371745142515473b27342739753b382753264714371b27174517321762073207120
private theorem box23791_15_gram42_checked : box23791_15_gram42.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram38_right = true :=
  Tree.checkToFrom_close_eq box23791_15_gram42_run (by decide +kernel)

def box23791_15_gram38 : Tree 12 := .split 43 0x43219283b18281324261647182617451649094a7908397538132548184718261806174519586853281325481438182618532813282617620b28798636352615260527532813282618721732153215021732071203210 0 7 (122699774546068) box23791_15_gram39 box23791_15_gram42
private theorem box23791_15_gram38_checked : box23791_15_gram38.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram37_left = true :=
  Tree.checkToFrom_split_eq box23791_15_gram38_run box23791_15_gram38_left_eq box23791_15_gram38_right_eq box23791_15_gram39_checked box23791_15_gram42_checked

private def box23791_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram37_right.bind (run row23791Orientation.signs 32 0x97a5976276a1a671a641a5416421a690a576a176a076a5624251a690649054907620712094a7a697a2979586a076908398639753a692a072635261526052853274514051923173215321802150212130762071203210a297958691869283986397536352615260528532753281325481a071826185217321532150212130732071203210))).map Grid.toRows)
private def box23791_15_gram43_run0 : Option (Grid 12) := box23791_15_gram43_run0Rows.map Grid.ofRows
private theorem box23791_15_gram43_run0_eq : (box23791_15_gram37_right.bind (run row23791Orientation.signs 32 0x97a5976276a1a671a641a5416421a690a576a176a076a5624251a690649054907620712094a7a697a2979586a076908398639753a692a072635261526052853274514051923173215321802150212130762071203210a297958691869283986397536352615260528532753281325481a071826185217321532150212130732071203210)) = box23791_15_gram43_run0 := by decide +kernel

private def box23791_15_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram43_run0.bind (run row23791Orientation.signs 32 0x97a5976276a1a671a641a5416421a690a576a176a076a5624251a690649054907620712094a7a697a2979586a076908398639753a692a072635261526052853274514051))).map Grid.toRows)
private def box23791_15_gram43_run32 : Option (Grid 12) := box23791_15_gram43_run32Rows.map Grid.ofRows
private theorem box23791_15_gram43_run32_eq : (box23791_15_gram43_run0.bind (run row23791Orientation.signs 32 0x97a5976276a1a671a641a5416421a690a576a176a076a5624251a690649054907620712094a7a697a2979586a076908398639753a692a072635261526052853274514051)) = box23791_15_gram43_run32 := by decide +kernel

private def box23791_15_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram43_run32.bind (run row23791Orientation.signs 2 0x97a59762))).map Grid.toRows)
private def box23791_15_gram43_run64 : Option (Grid 12) := box23791_15_gram43_run64Rows.map Grid.ofRows
private theorem box23791_15_gram43_run64_eq : (box23791_15_gram43_run32.bind (run row23791Orientation.signs 2 0x97a59762)) = box23791_15_gram43_run64 := by decide +kernel

private theorem box23791_15_gram43_run : box23791_15_gram37_right.bind (run row23791Orientation.signs 66 0x97a5976276a1a671a641a5416421a690a576a176a076a5624251a690649054907620712094a7a697a2979586a076908398639753a692a072635261526052853274514051923173215321802150212130762071203210a297958691869283986397536352615260528532753281325481a071826185217321532150212130732071203210) = box23791_15_gram43_run64 :=
  run_from_eq row23791Orientation.signs 32 34 0x97a5976276a1a671a641a5416421a690a576a176a076a5624251a690649054907620712094a7a697a2979586a076908398639753a692a072635261526052853274514051923173215321802150212130762071203210a297958691869283986397536352615260528532753281325481a071826185217321532150212130732071203210 box23791_15_gram43_run0_eq (run_from_eq row23791Orientation.signs 32 2 0x97a5976276a1a671a641a5416421a690a576a176a076a5624251a690649054907620712094a7a697a2979586a076908398639753a692a072635261526052853274514051 box23791_15_gram43_run32_eq (box23791_15_gram43_run64_eq))

def box23791_15_gram43 : Tree 12 := .close 66 0x97a5976276a1a671a641a5416421a690a576a176a076a5624251a690649054907620712094a7a697a2979586a076908398639753a692a072635261526052853274514051923173215321802150212130762071203210a297958691869283986397536352615260528532753281325481a071826185217321532150212130732071203210
private theorem box23791_15_gram43_checked : box23791_15_gram43.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram37_right = true :=
  Tree.checkToFrom_close_eq box23791_15_gram43_run (by decide +kernel)

def box23791_15_gram37 : Tree 12 := .split 0 0x0 1 2 (98583023166304) box23791_15_gram38 box23791_15_gram43
private theorem box23791_15_gram37_checked : box23791_15_gram37.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram31_right = true :=
  Tree.checkToFrom_split_eq box23791_15_gram37_run box23791_15_gram37_left_eq box23791_15_gram37_right_eq box23791_15_gram38_checked box23791_15_gram43_checked

def box23791_15_gram31 : Tree 12 := .split 0 0x0 0 7 (117582189809763) box23791_15_gram32 box23791_15_gram37
private theorem box23791_15_gram31_checked : box23791_15_gram31.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram25_right = true :=
  Tree.checkToFrom_split_eq box23791_15_gram31_run box23791_15_gram31_left_eq box23791_15_gram31_right_eq box23791_15_gram32_checked box23791_15_gram37_checked

def box23791_15_gram25 : Tree 12 := .split 30 0x738271826352605281326481826180615021213032106152605281328261502121303210615281328261213032108132826121303210615221303210 0 7 (107347020337153) box23791_15_gram26 box23791_15_gram31
theorem box23791_15_gram25_checked : box23791_15_gram25.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box23791_15_gram25_run box23791_15_gram25_left_eq box23791_15_gram25_right_eq box23791_15_gram26_checked box23791_15_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
