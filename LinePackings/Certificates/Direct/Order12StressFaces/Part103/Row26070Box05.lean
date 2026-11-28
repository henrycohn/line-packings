module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26070Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26070Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26070 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26070_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26070Pattern row26070Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box26070_5_start : Option (Grid 12) := box26070_5_startRows.map Grid.ofRows
private theorem box26070_5_start_eq : (some (angleStart row26070Pattern row26070Cuts (206004498580110, 206373934487043))) = box26070_5_start := by decide +kernel

private def box26070_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_5_start.bind (run row26070Orientation.signs 5 0xa19482735073b7533271))).map Grid.toRows)
private def box26070_5_gram0_run0 : Option (Grid 12) := box26070_5_gram0_run0Rows.map Grid.ofRows
private theorem box26070_5_gram0_run0_eq : (box26070_5_start.bind (run row26070Orientation.signs 5 0xa19482735073b7533271)) = box26070_5_gram0_run0 := by decide +kernel

private theorem box26070_5_gram0_run : box26070_5_start.bind (run row26070Orientation.signs 5 0xa19482735073b7533271) = box26070_5_gram0_run0 :=
  box26070_5_gram0_run0_eq

private def box26070_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_5_gram0_run0 0 0 1 10 (96968665631623) false).map Grid.toRows)
private def box26070_5_gram0_left : Option (Grid 12) := box26070_5_gram0_leftRows.map Grid.ofRows
private theorem box26070_5_gram0_left_eq : splitChild? row26070Orientation.signs box26070_5_gram0_run0 0 0 1 10 (96968665631623) false = box26070_5_gram0_left := by decide +kernel

private def box26070_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_5_gram0_run0 0 0 1 10 (96968665631623) true).map Grid.toRows)
private def box26070_5_gram0_right : Option (Grid 12) := box26070_5_gram0_rightRows.map Grid.ofRows
private theorem box26070_5_gram0_right_eq : splitChild? row26070Orientation.signs box26070_5_gram0_run0 0 0 1 10 (96968665631623) true = box26070_5_gram0_right := by decide +kernel

private def box26070_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_5_gram0_left.bind (run row26070Orientation.signs 6 0x97a4a9717451978354a19840))).map Grid.toRows)
private def box26070_5_gram1_run0 : Option (Grid 12) := box26070_5_gram1_run0Rows.map Grid.ofRows
private theorem box26070_5_gram1_run0_eq : (box26070_5_gram0_left.bind (run row26070Orientation.signs 6 0x97a4a9717451978354a19840)) = box26070_5_gram1_run0 := by decide +kernel

private theorem box26070_5_gram1_run : box26070_5_gram0_left.bind (run row26070Orientation.signs 6 0x97a4a9717451978354a19840) = box26070_5_gram1_run0 :=
  box26070_5_gram1_run0_eq

def box26070_5_gram1 : Tree 12 := .close 6 0x97a4a9717451978354a19840
private theorem box26070_5_gram1_checked : box26070_5_gram1.checkToFrom row26070Orientation.signs (fun _ => false) box26070_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box26070_5_gram1_run (by decide +kernel)

private def box26070_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_5_gram0_right.bind (run row26070Orientation.signs 17 0x21303210327121303210327121303210327121303210b1a591a4ba81327121303210))).map Grid.toRows)
private def box26070_5_gram2_run0 : Option (Grid 12) := box26070_5_gram2_run0Rows.map Grid.ofRows
private theorem box26070_5_gram2_run0_eq : (box26070_5_gram0_right.bind (run row26070Orientation.signs 17 0x21303210327121303210327121303210327121303210b1a591a4ba81327121303210)) = box26070_5_gram2_run0 := by decide +kernel

private theorem box26070_5_gram2_run : box26070_5_gram0_right.bind (run row26070Orientation.signs 17 0x21303210327121303210327121303210327121303210b1a591a4ba81327121303210) = box26070_5_gram2_run0 :=
  box26070_5_gram2_run0_eq

private def box26070_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_5_gram2_run0 0 0 3 10 (-92153436929698) false).map Grid.toRows)
private def box26070_5_gram2_left : Option (Grid 12) := box26070_5_gram2_leftRows.map Grid.ofRows
private theorem box26070_5_gram2_left_eq : splitChild? row26070Orientation.signs box26070_5_gram2_run0 0 0 3 10 (-92153436929698) false = box26070_5_gram2_left := by decide +kernel

private def box26070_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_5_gram2_run0 0 0 3 10 (-92153436929698) true).map Grid.toRows)
private def box26070_5_gram2_right : Option (Grid 12) := box26070_5_gram2_rightRows.map Grid.ofRows
private theorem box26070_5_gram2_right_eq : splitChild? row26070Orientation.signs box26070_5_gram2_run0 0 0 3 10 (-92153436929698) true = box26070_5_gram2_right := by decide +kernel

private def box26070_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_5_gram2_left.bind (run row26070Orientation.signs 8 0x405154a354a14390a19491a3a093a983))).map Grid.toRows)
private def box26070_5_gram3_run0 : Option (Grid 12) := box26070_5_gram3_run0Rows.map Grid.ofRows
private theorem box26070_5_gram3_run0_eq : (box26070_5_gram2_left.bind (run row26070Orientation.signs 8 0x405154a354a14390a19491a3a093a983)) = box26070_5_gram3_run0 := by decide +kernel

private theorem box26070_5_gram3_run : box26070_5_gram2_left.bind (run row26070Orientation.signs 8 0x405154a354a14390a19491a3a093a983) = box26070_5_gram3_run0 :=
  box26070_5_gram3_run0_eq

private def box26070_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_5_gram3_run0 0 0 3 10 (-120551478189714) false).map Grid.toRows)
private def box26070_5_gram3_left : Option (Grid 12) := box26070_5_gram3_leftRows.map Grid.ofRows
private theorem box26070_5_gram3_left_eq : splitChild? row26070Orientation.signs box26070_5_gram3_run0 0 0 3 10 (-120551478189714) false = box26070_5_gram3_left := by decide +kernel

private def box26070_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_5_gram3_run0 0 0 3 10 (-120551478189714) true).map Grid.toRows)
private def box26070_5_gram3_right : Option (Grid 12) := box26070_5_gram3_rightRows.map Grid.ofRows
private theorem box26070_5_gram3_right_eq : splitChild? row26070Orientation.signs box26070_5_gram3_run0 0 0 3 10 (-120551478189714) true = box26070_5_gram3_right := by decide +kernel

private def box26070_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_5_gram3_left.bind (run row26070Orientation.signs 1 0xa031))).map Grid.toRows)
private def box26070_5_gram4_run0 : Option (Grid 12) := box26070_5_gram4_run0Rows.map Grid.ofRows
private theorem box26070_5_gram4_run0_eq : (box26070_5_gram3_left.bind (run row26070Orientation.signs 1 0xa031)) = box26070_5_gram4_run0 := by decide +kernel

private theorem box26070_5_gram4_run : box26070_5_gram3_left.bind (run row26070Orientation.signs 1 0xa031) = box26070_5_gram4_run0 :=
  box26070_5_gram4_run0_eq

def box26070_5_gram4 : Tree 12 := .close 1 0xa031
private theorem box26070_5_gram4_checked : box26070_5_gram4.checkToFrom row26070Orientation.signs (fun _ => false) box26070_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box26070_5_gram4_run (by decide +kernel)

private def box26070_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_5_gram3_right.bind (run row26070Orientation.signs 32 0xa97292a0a290a920a29792b69783b281b9718271b72198a092a0a940a29792b6819397838073b781b2814081b971b2718271b72198a084a0a940b7a887a390a381939783a0739840))).map Grid.toRows)
private def box26070_5_gram5_run0 : Option (Grid 12) := box26070_5_gram5_run0Rows.map Grid.ofRows
private theorem box26070_5_gram5_run0_eq : (box26070_5_gram3_right.bind (run row26070Orientation.signs 32 0xa97292a0a290a920a29792b69783b281b9718271b72198a092a0a940a29792b6819397838073b781b2814081b971b2718271b72198a084a0a940b7a887a390a381939783a0739840)) = box26070_5_gram5_run0 := by decide +kernel

private def box26070_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_5_gram5_run0.bind (run row26070Orientation.signs 4 0xa97292a0a290a920))).map Grid.toRows)
private def box26070_5_gram5_run32 : Option (Grid 12) := box26070_5_gram5_run32Rows.map Grid.ofRows
private theorem box26070_5_gram5_run32_eq : (box26070_5_gram5_run0.bind (run row26070Orientation.signs 4 0xa97292a0a290a920)) = box26070_5_gram5_run32 := by decide +kernel

private theorem box26070_5_gram5_run : box26070_5_gram3_right.bind (run row26070Orientation.signs 36 0xa97292a0a290a920a29792b69783b281b9718271b72198a092a0a940a29792b6819397838073b781b2814081b971b2718271b72198a084a0a940b7a887a390a381939783a0739840) = box26070_5_gram5_run32 :=
  run_from_eq row26070Orientation.signs 32 4 0xa97292a0a290a920a29792b69783b281b9718271b72198a092a0a940a29792b6819397838073b781b2814081b971b2718271b72198a084a0a940b7a887a390a381939783a0739840 box26070_5_gram5_run0_eq (box26070_5_gram5_run32_eq)

def box26070_5_gram5 : Tree 12 := .close 36 0xa97292a0a290a920a29792b69783b281b9718271b72198a092a0a940a29792b6819397838073b781b2814081b971b2718271b72198a084a0a940b7a887a390a381939783a0739840
private theorem box26070_5_gram5_checked : box26070_5_gram5.checkToFrom row26070Orientation.signs (fun _ => false) box26070_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box26070_5_gram5_run (by decide +kernel)

def box26070_5_gram3 : Tree 12 := .split 8 0x405154a354a14390a19491a3a093a983 3 10 (-120551478189714) box26070_5_gram4 box26070_5_gram5
private theorem box26070_5_gram3_checked : box26070_5_gram3.checkToFrom row26070Orientation.signs (fun _ => false) box26070_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box26070_5_gram3_run box26070_5_gram3_left_eq box26070_5_gram3_right_eq box26070_5_gram4_checked box26070_5_gram5_checked

private theorem box26070_5_gram6_run : box26070_5_gram2_right.bind (run row26070Orientation.signs 0 0x0) = box26070_5_gram2_right :=
  run_from_zero row26070Orientation.signs 0 box26070_5_gram2_right

private def box26070_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_5_gram2_right 0 0 1 10 (135366638346837) false).map Grid.toRows)
private def box26070_5_gram6_left : Option (Grid 12) := box26070_5_gram6_leftRows.map Grid.ofRows
private theorem box26070_5_gram6_left_eq : splitChild? row26070Orientation.signs box26070_5_gram2_right 0 0 1 10 (135366638346837) false = box26070_5_gram6_left := by decide +kernel

private def box26070_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_5_gram2_right 0 0 1 10 (135366638346837) true).map Grid.toRows)
private def box26070_5_gram6_right : Option (Grid 12) := box26070_5_gram6_rightRows.map Grid.ofRows
private theorem box26070_5_gram6_right_eq : splitChild? row26070Orientation.signs box26070_5_gram2_right 0 0 1 10 (135366638346837) true = box26070_5_gram6_right := by decide +kernel

private def box26070_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_5_gram6_left.bind (run row26070Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box26070_5_gram7_run0 : Option (Grid 12) := box26070_5_gram7_run0Rows.map Grid.ofRows
private theorem box26070_5_gram7_run0_eq : (box26070_5_gram6_left.bind (run row26070Orientation.signs 1 0x54a1)) = box26070_5_gram7_run0 := by decide +kernel

private theorem box26070_5_gram7_run : box26070_5_gram6_left.bind (run row26070Orientation.signs 1 0x54a1) = box26070_5_gram7_run0 :=
  box26070_5_gram7_run0_eq

private def box26070_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_5_gram7_run0 0 0 3 10 (-56108772507838) false).map Grid.toRows)
private def box26070_5_gram7_left : Option (Grid 12) := box26070_5_gram7_leftRows.map Grid.ofRows
private theorem box26070_5_gram7_left_eq : splitChild? row26070Orientation.signs box26070_5_gram7_run0 0 0 3 10 (-56108772507838) false = box26070_5_gram7_left := by decide +kernel

private def box26070_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_5_gram7_run0 0 0 3 10 (-56108772507838) true).map Grid.toRows)
private def box26070_5_gram7_right : Option (Grid 12) := box26070_5_gram7_rightRows.map Grid.ofRows
private theorem box26070_5_gram7_right_eq : splitChild? row26070Orientation.signs box26070_5_gram7_run0 0 0 3 10 (-56108772507838) true = box26070_5_gram7_right := by decide +kernel

private def box26070_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_5_gram7_left.bind (run row26070Orientation.signs 21 0xb781b281927182712180819397839173827198408193978340519840b7a8509787a395a3a07340519541))).map Grid.toRows)
private def box26070_5_gram8_run0 : Option (Grid 12) := box26070_5_gram8_run0Rows.map Grid.ofRows
private theorem box26070_5_gram8_run0_eq : (box26070_5_gram7_left.bind (run row26070Orientation.signs 21 0xb781b281927182712180819397839173827198408193978340519840b7a8509787a395a3a07340519541)) = box26070_5_gram8_run0 := by decide +kernel

private theorem box26070_5_gram8_run : box26070_5_gram7_left.bind (run row26070Orientation.signs 21 0xb781b281927182712180819397839173827198408193978340519840b7a8509787a395a3a07340519541) = box26070_5_gram8_run0 :=
  box26070_5_gram8_run0_eq

private def box26070_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_5_gram8_run0 0 0 1 10 (116167651989230) false).map Grid.toRows)
private def box26070_5_gram8_left : Option (Grid 12) := box26070_5_gram8_leftRows.map Grid.ofRows
private theorem box26070_5_gram8_left_eq : splitChild? row26070Orientation.signs box26070_5_gram8_run0 0 0 1 10 (116167651989230) false = box26070_5_gram8_left := by decide +kernel

private def box26070_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_5_gram8_run0 0 0 1 10 (116167651989230) true).map Grid.toRows)
private def box26070_5_gram8_right : Option (Grid 12) := box26070_5_gram8_rightRows.map Grid.ofRows
private theorem box26070_5_gram8_right_eq : splitChild? row26070Orientation.signs box26070_5_gram8_run0 0 0 1 10 (116167651989230) true = box26070_5_gram8_right := by decide +kernel

private def box26070_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_5_gram8_left.bind (run row26070Orientation.signs 32 0x21b7b296b1a5b975b962ba21b72192a0a290a9402130321032a792b6b296b975a09292a1a271b721a2902180a29792b6b296b975b281927182719541b7212180b2969173ba81b781b281b97192718271b721218091a7b29681939783b971a9409840405154a1a051))).map Grid.toRows)
private def box26070_5_gram9_run0 : Option (Grid 12) := box26070_5_gram9_run0Rows.map Grid.ofRows
private theorem box26070_5_gram9_run0_eq : (box26070_5_gram8_left.bind (run row26070Orientation.signs 32 0x21b7b296b1a5b975b962ba21b72192a0a290a9402130321032a792b6b296b975a09292a1a271b721a2902180a29792b6b296b975b281927182719541b7212180b2969173ba81b781b281b97192718271b721218091a7b29681939783b971a9409840405154a1a051)) = box26070_5_gram9_run0 := by decide +kernel

private def box26070_5_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_5_gram9_run0.bind (run row26070Orientation.signs 20 0x21b7b296b1a5b975b962ba21b72192a0a290a9402130321032a792b6b296b975a09292a1a271b721))).map Grid.toRows)
private def box26070_5_gram9_run32 : Option (Grid 12) := box26070_5_gram9_run32Rows.map Grid.ofRows
private theorem box26070_5_gram9_run32_eq : (box26070_5_gram9_run0.bind (run row26070Orientation.signs 20 0x21b7b296b1a5b975b962ba21b72192a0a290a9402130321032a792b6b296b975a09292a1a271b721)) = box26070_5_gram9_run32 := by decide +kernel

private theorem box26070_5_gram9_run : box26070_5_gram8_left.bind (run row26070Orientation.signs 52 0x21b7b296b1a5b975b962ba21b72192a0a290a9402130321032a792b6b296b975a09292a1a271b721a2902180a29792b6b296b975b281927182719541b7212180b2969173ba81b781b281b97192718271b721218091a7b29681939783b971a9409840405154a1a051) = box26070_5_gram9_run32 :=
  run_from_eq row26070Orientation.signs 32 20 0x21b7b296b1a5b975b962ba21b72192a0a290a9402130321032a792b6b296b975a09292a1a271b721a2902180a29792b6b296b975b281927182719541b7212180b2969173ba81b781b281b97192718271b721218091a7b29681939783b971a9409840405154a1a051 box26070_5_gram9_run0_eq (box26070_5_gram9_run32_eq)

def box26070_5_gram9 : Tree 12 := .close 52 0x21b7b296b1a5b975b962ba21b72192a0a290a9402130321032a792b6b296b975a09292a1a271b721a2902180a29792b6b296b975b281927182719541b7212180b2969173ba81b781b281b97192718271b721218091a7b29681939783b971a9409840405154a1a051
private theorem box26070_5_gram9_checked : box26070_5_gram9.checkToFrom row26070Orientation.signs (fun _ => false) box26070_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box26070_5_gram9_run (by decide +kernel)

private def box26070_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_5_gram8_right.bind (run row26070Orientation.signs 8 0x21b7b296b781b9719271b1a591a4ba81))).map Grid.toRows)
private def box26070_5_gram10_run0 : Option (Grid 12) := box26070_5_gram10_run0Rows.map Grid.ofRows
private theorem box26070_5_gram10_run0_eq : (box26070_5_gram8_right.bind (run row26070Orientation.signs 8 0x21b7b296b781b9719271b1a591a4ba81)) = box26070_5_gram10_run0 := by decide +kernel

private theorem box26070_5_gram10_run : box26070_5_gram8_right.bind (run row26070Orientation.signs 8 0x21b7b296b781b9719271b1a591a4ba81) = box26070_5_gram10_run0 :=
  box26070_5_gram10_run0_eq

def box26070_5_gram10 : Tree 12 := .close 8 0x21b7b296b781b9719271b1a591a4ba81
private theorem box26070_5_gram10_checked : box26070_5_gram10.checkToFrom row26070Orientation.signs (fun _ => false) box26070_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box26070_5_gram10_run (by decide +kernel)

def box26070_5_gram8 : Tree 12 := .split 21 0xb781b281927182712180819397839173827198408193978340519840b7a8509787a395a3a07340519541 1 10 (116167651989230) box26070_5_gram9 box26070_5_gram10
private theorem box26070_5_gram8_checked : box26070_5_gram8.checkToFrom row26070Orientation.signs (fun _ => false) box26070_5_gram7_left = true :=
  Tree.checkToFrom_split_eq box26070_5_gram8_run box26070_5_gram8_left_eq box26070_5_gram8_right_eq box26070_5_gram9_checked box26070_5_gram10_checked

private def box26070_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_5_gram7_right.bind (run row26070Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box26070_5_gram11_run0 : Option (Grid 12) := box26070_5_gram11_run0Rows.map Grid.ofRows
private theorem box26070_5_gram11_run0_eq : (box26070_5_gram7_right.bind (run row26070Orientation.signs 1 0x87a3)) = box26070_5_gram11_run0 := by decide +kernel

private theorem box26070_5_gram11_run : box26070_5_gram7_right.bind (run row26070Orientation.signs 1 0x87a3) = box26070_5_gram11_run0 :=
  box26070_5_gram11_run0_eq

def box26070_5_gram11 : Tree 12 := .close 1 0x87a3
private theorem box26070_5_gram11_checked : box26070_5_gram11.checkToFrom row26070Orientation.signs (fun _ => false) box26070_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box26070_5_gram11_run (by decide +kernel)

def box26070_5_gram7 : Tree 12 := .split 1 0x54a1 3 10 (-56108772507838) box26070_5_gram8 box26070_5_gram11
private theorem box26070_5_gram7_checked : box26070_5_gram7.checkToFrom row26070Orientation.signs (fun _ => false) box26070_5_gram6_left = true :=
  Tree.checkToFrom_split_eq box26070_5_gram7_run box26070_5_gram7_left_eq box26070_5_gram7_right_eq box26070_5_gram8_checked box26070_5_gram11_checked

private def box26070_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_5_gram6_right.bind (run row26070Orientation.signs 9 0xb296b971b2719271b7a8b1a591a487a1ba81))).map Grid.toRows)
private def box26070_5_gram12_run0 : Option (Grid 12) := box26070_5_gram12_run0Rows.map Grid.ofRows
private theorem box26070_5_gram12_run0_eq : (box26070_5_gram6_right.bind (run row26070Orientation.signs 9 0xb296b971b2719271b7a8b1a591a487a1ba81)) = box26070_5_gram12_run0 := by decide +kernel

private theorem box26070_5_gram12_run : box26070_5_gram6_right.bind (run row26070Orientation.signs 9 0xb296b971b2719271b7a8b1a591a487a1ba81) = box26070_5_gram12_run0 :=
  box26070_5_gram12_run0_eq

def box26070_5_gram12 : Tree 12 := .close 9 0xb296b971b2719271b7a8b1a591a487a1ba81
private theorem box26070_5_gram12_checked : box26070_5_gram12.checkToFrom row26070Orientation.signs (fun _ => false) box26070_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box26070_5_gram12_run (by decide +kernel)

def box26070_5_gram6 : Tree 12 := .split 0 0x0 1 10 (135366638346837) box26070_5_gram7 box26070_5_gram12
private theorem box26070_5_gram6_checked : box26070_5_gram6.checkToFrom row26070Orientation.signs (fun _ => false) box26070_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box26070_5_gram6_run box26070_5_gram6_left_eq box26070_5_gram6_right_eq box26070_5_gram7_checked box26070_5_gram12_checked

def box26070_5_gram2 : Tree 12 := .split 17 0x21303210327121303210327121303210327121303210b1a591a4ba81327121303210 3 10 (-92153436929698) box26070_5_gram3 box26070_5_gram6
private theorem box26070_5_gram2_checked : box26070_5_gram2.checkToFrom row26070Orientation.signs (fun _ => false) box26070_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box26070_5_gram2_run box26070_5_gram2_left_eq box26070_5_gram2_right_eq box26070_5_gram3_checked box26070_5_gram6_checked

def box26070_5_gram0 : Tree 12 := .split 5 0xa19482735073b7533271 1 10 (96968665631623) box26070_5_gram1 box26070_5_gram2
private theorem box26070_5_gram0_checked : box26070_5_gram0.checkToFrom row26070Orientation.signs (fun _ => false) box26070_5_start = true :=
  Tree.checkToFrom_split_eq box26070_5_gram0_run box26070_5_gram0_left_eq box26070_5_gram0_right_eq box26070_5_gram1_checked box26070_5_gram2_checked

def box26070_5 : CoherenceTree 12 := .box box26070_5_gram0

theorem box26070_5_checked : box26070_5.withAngles row26070Pattern row26070Orientation.signs row26070Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26070Pattern) (s := row26070Orientation.signs) (cuts := row26070Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box26070_5_gram0)
    box26070_5_start_eq box26070_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
