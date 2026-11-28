module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23791 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23791_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23791Pattern row23791Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box23791_3_start : Option (Grid 12) := box23791_3_startRows.map Grid.ofRows
private theorem box23791_3_start_eq : (some (angleStart row23791Pattern row23791Cuts (204896190859312, 205265626766245))) = box23791_3_start := by decide +kernel

private def box23791_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_3_start.bind (run row23791Orientation.signs 3 0x738221602130))).map Grid.toRows)
private def box23791_3_gram0_run0 : Option (Grid 12) := box23791_3_gram0_run0Rows.map Grid.ofRows
private theorem box23791_3_gram0_run0_eq : (box23791_3_start.bind (run row23791Orientation.signs 3 0x738221602130)) = box23791_3_gram0_run0 := by decide +kernel

private theorem box23791_3_gram0_run : box23791_3_start.bind (run row23791Orientation.signs 3 0x738221602130) = box23791_3_gram0_run0 :=
  box23791_3_gram0_run0_eq

private def box23791_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_3_gram0_run0 0 0 0 7 (116850171863661) false).map Grid.toRows)
private def box23791_3_gram0_left : Option (Grid 12) := box23791_3_gram0_leftRows.map Grid.ofRows
private theorem box23791_3_gram0_left_eq : splitChild? row23791Orientation.signs box23791_3_gram0_run0 0 0 0 7 (116850171863661) false = box23791_3_gram0_left := by decide +kernel

private def box23791_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_3_gram0_run0 0 0 0 7 (116850171863661) true).map Grid.toRows)
private def box23791_3_gram0_right : Option (Grid 12) := box23791_3_gram0_rightRows.map Grid.ofRows
private theorem box23791_3_gram0_right_eq : splitChild? row23791Orientation.signs box23791_3_gram0_run0 0 0 0 7 (116850171863661) true = box23791_3_gram0_right := by decide +kernel

private def box23791_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_3_gram0_left.bind (run row23791Orientation.signs 12 0x768171207395975370828061213073203210615221303210))).map Grid.toRows)
private def box23791_3_gram1_run0 : Option (Grid 12) := box23791_3_gram1_run0Rows.map Grid.ofRows
private theorem box23791_3_gram1_run0_eq : (box23791_3_gram0_left.bind (run row23791Orientation.signs 12 0x768171207395975370828061213073203210615221303210)) = box23791_3_gram1_run0 := by decide +kernel

private theorem box23791_3_gram1_run : box23791_3_gram0_left.bind (run row23791Orientation.signs 12 0x768171207395975370828061213073203210615221303210) = box23791_3_gram1_run0 :=
  box23791_3_gram1_run0_eq

private def box23791_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_3_gram1_run0 0 0 0 7 (72642457728249) false).map Grid.toRows)
private def box23791_3_gram1_left : Option (Grid 12) := box23791_3_gram1_leftRows.map Grid.ofRows
private theorem box23791_3_gram1_left_eq : splitChild? row23791Orientation.signs box23791_3_gram1_run0 0 0 0 7 (72642457728249) false = box23791_3_gram1_left := by decide +kernel

private def box23791_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_3_gram1_run0 0 0 0 7 (72642457728249) true).map Grid.toRows)
private def box23791_3_gram1_right : Option (Grid 12) := box23791_3_gram1_rightRows.map Grid.ofRows
private theorem box23791_3_gram1_right_eq : splitChild? row23791Orientation.signs box23791_3_gram1_run0 0 0 0 7 (72642457728249) true = box23791_3_gram1_right := by decide +kernel

private def box23791_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_3_gram1_left.bind (run row23791Orientation.signs 22 0xa061a031a690a390a1606150a140a697a07690765076a072607270627690a697768197609750713076207320))).map Grid.toRows)
private def box23791_3_gram2_run0 : Option (Grid 12) := box23791_3_gram2_run0Rows.map Grid.ofRows
private theorem box23791_3_gram2_run0_eq : (box23791_3_gram1_left.bind (run row23791Orientation.signs 22 0xa061a031a690a390a1606150a140a697a07690765076a072607270627690a697768197609750713076207320)) = box23791_3_gram2_run0 := by decide +kernel

private theorem box23791_3_gram2_run : box23791_3_gram1_left.bind (run row23791Orientation.signs 22 0xa061a031a690a390a1606150a140a697a07690765076a072607270627690a697768197609750713076207320) = box23791_3_gram2_run0 :=
  box23791_3_gram2_run0_eq

def box23791_3_gram2 : Tree 12 := .close 22 0xa061a031a690a390a1606150a140a697a07690765076a072607270627690a697768197609750713076207320
private theorem box23791_3_gram2_checked : box23791_3_gram2.checkToFrom row23791Orientation.signs (fun _ => false) box23791_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box23791_3_gram2_run (by decide +kernel)

private theorem box23791_3_gram3_run : box23791_3_gram1_right.bind (run row23791Orientation.signs 0 0x0) = box23791_3_gram1_right :=
  run_from_zero row23791Orientation.signs 0 box23791_3_gram1_right

private def box23791_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_3_gram1_right 0 0 1 2 (79786063214280) false).map Grid.toRows)
private def box23791_3_gram3_left : Option (Grid 12) := box23791_3_gram3_leftRows.map Grid.ofRows
private theorem box23791_3_gram3_left_eq : splitChild? row23791Orientation.signs box23791_3_gram1_right 0 0 1 2 (79786063214280) false = box23791_3_gram3_left := by decide +kernel

private def box23791_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_3_gram1_right 0 0 1 2 (79786063214280) true).map Grid.toRows)
private def box23791_3_gram3_right : Option (Grid 12) := box23791_3_gram3_rightRows.map Grid.ofRows
private theorem box23791_3_gram3_right_eq : splitChild? row23791Orientation.signs box23791_3_gram1_right 0 0 1 2 (79786063214280) true = box23791_3_gram3_right := by decide +kernel

private def box23791_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_3_gram3_left.bind (run row23791Orientation.signs 24 0x928398636432813264818261806163103210635261526052813282615321502121603210605221606021502161204210))).map Grid.toRows)
private def box23791_3_gram4_run0 : Option (Grid 12) := box23791_3_gram4_run0Rows.map Grid.ofRows
private theorem box23791_3_gram4_run0_eq : (box23791_3_gram3_left.bind (run row23791Orientation.signs 24 0x928398636432813264818261806163103210635261526052813282615321502121603210605221606021502161204210)) = box23791_3_gram4_run0 := by decide +kernel

private theorem box23791_3_gram4_run : box23791_3_gram3_left.bind (run row23791Orientation.signs 24 0x928398636432813264818261806163103210635261526052813282615321502121603210605221606021502161204210) = box23791_3_gram4_run0 :=
  box23791_3_gram4_run0_eq

private def box23791_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_3_gram4_run0 0 0 0 7 (94746314795955) false).map Grid.toRows)
private def box23791_3_gram4_left : Option (Grid 12) := box23791_3_gram4_leftRows.map Grid.ofRows
private theorem box23791_3_gram4_left_eq : splitChild? row23791Orientation.signs box23791_3_gram4_run0 0 0 0 7 (94746314795955) false = box23791_3_gram4_left := by decide +kernel

private def box23791_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_3_gram4_run0 0 0 0 7 (94746314795955) true).map Grid.toRows)
private def box23791_3_gram4_right : Option (Grid 12) := box23791_3_gram4_rightRows.map Grid.ofRows
private theorem box23791_3_gram4_right_eq : splitChild? row23791Orientation.signs box23791_3_gram4_run0 0 0 0 7 (94746314795955) true = box23791_3_gram4_right := by decide +kernel

private def box23791_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_3_gram4_left.bind (run row23791Orientation.signs 32 0x31707310739571a47451a17671a47453a182753243215470a8604260a297a896a0767395a072753264709760a697a29764814381769097607460762073207120))).map Grid.toRows)
private def box23791_3_gram5_run0 : Option (Grid 12) := box23791_3_gram5_run0Rows.map Grid.ofRows
private theorem box23791_3_gram5_run0_eq : (box23791_3_gram4_left.bind (run row23791Orientation.signs 32 0x31707310739571a47451a17671a47453a182753243215470a8604260a297a896a0767395a072753264709760a697a29764814381769097607460762073207120)) = box23791_3_gram5_run0 := by decide +kernel

private theorem box23791_3_gram5_run : box23791_3_gram4_left.bind (run row23791Orientation.signs 32 0x31707310739571a47451a17671a47453a182753243215470a8604260a297a896a0767395a072753264709760a697a29764814381769097607460762073207120) = box23791_3_gram5_run0 :=
  box23791_3_gram5_run0_eq

def box23791_3_gram5 : Tree 12 := .close 32 0x31707310739571a47451a17671a47453a182753243215470a8604260a297a896a0767395a072753264709760a697a29764814381769097607460762073207120
private theorem box23791_3_gram5_checked : box23791_3_gram5.checkToFrom row23791Orientation.signs (fun _ => false) box23791_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box23791_3_gram5_run (by decide +kernel)

private def box23791_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_3_gram4_right.bind (run row23791Orientation.signs 5 0xb2878761746076207120))).map Grid.toRows)
private def box23791_3_gram6_run0 : Option (Grid 12) := box23791_3_gram6_run0Rows.map Grid.ofRows
private theorem box23791_3_gram6_run0_eq : (box23791_3_gram4_right.bind (run row23791Orientation.signs 5 0xb2878761746076207120)) = box23791_3_gram6_run0 := by decide +kernel

private theorem box23791_3_gram6_run : box23791_3_gram4_right.bind (run row23791Orientation.signs 5 0xb2878761746076207120) = box23791_3_gram6_run0 :=
  box23791_3_gram6_run0_eq

private def box23791_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_3_gram6_run0 0 0 1 2 (65934115898709) false).map Grid.toRows)
private def box23791_3_gram6_left : Option (Grid 12) := box23791_3_gram6_leftRows.map Grid.ofRows
private theorem box23791_3_gram6_left_eq : splitChild? row23791Orientation.signs box23791_3_gram6_run0 0 0 1 2 (65934115898709) false = box23791_3_gram6_left := by decide +kernel

private def box23791_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_3_gram6_run0 0 0 1 2 (65934115898709) true).map Grid.toRows)
private def box23791_3_gram6_right : Option (Grid 12) := box23791_3_gram6_rightRows.map Grid.ofRows
private theorem box23791_3_gram6_right_eq : splitChild? row23791Orientation.signs box23791_3_gram6_run0 0 0 1 2 (65934115898709) true = box23791_3_gram6_right := by decide +kernel

private def box23791_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_3_gram6_left.bind (run row23791Orientation.signs 20 0xb182b1728132b281b271826171602160762071b4b184b18260528432813282613251502161204210))).map Grid.toRows)
private def box23791_3_gram7_run0 : Option (Grid 12) := box23791_3_gram7_run0Rows.map Grid.ofRows
private theorem box23791_3_gram7_run0_eq : (box23791_3_gram6_left.bind (run row23791Orientation.signs 20 0xb182b1728132b281b271826171602160762071b4b184b18260528432813282613251502161204210)) = box23791_3_gram7_run0 := by decide +kernel

private theorem box23791_3_gram7_run : box23791_3_gram6_left.bind (run row23791Orientation.signs 20 0xb182b1728132b281b271826171602160762071b4b184b18260528432813282613251502161204210) = box23791_3_gram7_run0 :=
  box23791_3_gram7_run0_eq

def box23791_3_gram7 : Tree 12 := .close 20 0xb182b1728132b281b271826171602160762071b4b184b18260528432813282613251502161204210
private theorem box23791_3_gram7_checked : box23791_3_gram7.checkToFrom row23791Orientation.signs (fun _ => false) box23791_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box23791_3_gram7_run (by decide +kernel)

private def box23791_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_3_gram6_right.bind (run row23791Orientation.signs 32 0x21b442b3b2734273b382b1824371b2717321432142b771b4b273b382b18281324381b2818261746076206410b184615260528132826184215021732071203210))).map Grid.toRows)
private def box23791_3_gram8_run0 : Option (Grid 12) := box23791_3_gram8_run0Rows.map Grid.ofRows
private theorem box23791_3_gram8_run0_eq : (box23791_3_gram6_right.bind (run row23791Orientation.signs 32 0x21b442b3b2734273b382b1824371b2717321432142b771b4b273b382b18281324381b2818261746076206410b184615260528132826184215021732071203210)) = box23791_3_gram8_run0 := by decide +kernel

private theorem box23791_3_gram8_run : box23791_3_gram6_right.bind (run row23791Orientation.signs 32 0x21b442b3b2734273b382b1824371b2717321432142b771b4b273b382b18281324381b2818261746076206410b184615260528132826184215021732071203210) = box23791_3_gram8_run0 :=
  box23791_3_gram8_run0_eq

def box23791_3_gram8 : Tree 12 := .close 32 0x21b442b3b2734273b382b1824371b2717321432142b771b4b273b382b18281324381b2818261746076206410b184615260528132826184215021732071203210
private theorem box23791_3_gram8_checked : box23791_3_gram8.checkToFrom row23791Orientation.signs (fun _ => false) box23791_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box23791_3_gram8_run (by decide +kernel)

def box23791_3_gram6 : Tree 12 := .split 5 0xb2878761746076207120 1 2 (65934115898709) box23791_3_gram7 box23791_3_gram8
private theorem box23791_3_gram6_checked : box23791_3_gram6.checkToFrom row23791Orientation.signs (fun _ => false) box23791_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box23791_3_gram6_run box23791_3_gram6_left_eq box23791_3_gram6_right_eq box23791_3_gram7_checked box23791_3_gram8_checked

def box23791_3_gram4 : Tree 12 := .split 24 0x928398636432813264818261806163103210635261526052813282615321502121603210605221606021502161204210 0 7 (94746314795955) box23791_3_gram5 box23791_3_gram6
private theorem box23791_3_gram4_checked : box23791_3_gram4.checkToFrom row23791Orientation.signs (fun _ => false) box23791_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box23791_3_gram4_run box23791_3_gram4_left_eq box23791_3_gram4_right_eq box23791_3_gram5_checked box23791_3_gram6_checked

private def box23791_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_3_gram3_right.bind (run row23791Orientation.signs 32 0x31707310739571b4b184b1827532813284b182617451532171b4b184b273b382b18274602130b273b382b273b382b273b382768164818261642132107395b2739753b3826152605287327532843281328261425154702130732071203210b287739561528732753281325481826153215021213073203210739597536152853275328132213073203210))).map Grid.toRows)
private def box23791_3_gram9_run0 : Option (Grid 12) := box23791_3_gram9_run0Rows.map Grid.ofRows
private theorem box23791_3_gram9_run0_eq : (box23791_3_gram3_right.bind (run row23791Orientation.signs 32 0x31707310739571b4b184b1827532813284b182617451532171b4b184b273b382b18274602130b273b382b273b382b273b382768164818261642132107395b2739753b3826152605287327532843281328261425154702130732071203210b287739561528732753281325481826153215021213073203210739597536152853275328132213073203210)) = box23791_3_gram9_run0 := by decide +kernel

private def box23791_3_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_3_gram9_run0.bind (run row23791Orientation.signs 32 0x31707310739571b4b184b1827532813284b182617451532171b4b184b273b382b18274602130b273b382b273b382b273b382768164818261642132107395b2739753b382615260528732))).map Grid.toRows)
private def box23791_3_gram9_run32 : Option (Grid 12) := box23791_3_gram9_run32Rows.map Grid.ofRows
private theorem box23791_3_gram9_run32_eq : (box23791_3_gram9_run0.bind (run row23791Orientation.signs 32 0x31707310739571b4b184b1827532813284b182617451532171b4b184b273b382b18274602130b273b382b273b382b273b382768164818261642132107395b2739753b382615260528732)) = box23791_3_gram9_run32 := by decide +kernel

private def box23791_3_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_3_gram9_run32.bind (run row23791Orientation.signs 5 0x31707310739571b4b184))).map Grid.toRows)
private def box23791_3_gram9_run64 : Option (Grid 12) := box23791_3_gram9_run64Rows.map Grid.ofRows
private theorem box23791_3_gram9_run64_eq : (box23791_3_gram9_run32.bind (run row23791Orientation.signs 5 0x31707310739571b4b184)) = box23791_3_gram9_run64 := by decide +kernel

private theorem box23791_3_gram9_run : box23791_3_gram3_right.bind (run row23791Orientation.signs 69 0x31707310739571b4b184b1827532813284b182617451532171b4b184b273b382b18274602130b273b382b273b382b273b382768164818261642132107395b2739753b3826152605287327532843281328261425154702130732071203210b287739561528732753281325481826153215021213073203210739597536152853275328132213073203210) = box23791_3_gram9_run64 :=
  run_from_eq row23791Orientation.signs 32 37 0x31707310739571b4b184b1827532813284b182617451532171b4b184b273b382b18274602130b273b382b273b382b273b382768164818261642132107395b2739753b3826152605287327532843281328261425154702130732071203210b287739561528732753281325481826153215021213073203210739597536152853275328132213073203210 box23791_3_gram9_run0_eq (run_from_eq row23791Orientation.signs 32 5 0x31707310739571b4b184b1827532813284b182617451532171b4b184b273b382b18274602130b273b382b273b382b273b382768164818261642132107395b2739753b382615260528732 box23791_3_gram9_run32_eq (box23791_3_gram9_run64_eq))

def box23791_3_gram9 : Tree 12 := .close 69 0x31707310739571b4b184b1827532813284b182617451532171b4b184b273b382b18274602130b273b382b273b382b273b382768164818261642132107395b2739753b3826152605287327532843281328261425154702130732071203210b287739561528732753281325481826153215021213073203210739597536152853275328132213073203210
private theorem box23791_3_gram9_checked : box23791_3_gram9.checkToFrom row23791Orientation.signs (fun _ => false) box23791_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box23791_3_gram9_run (by decide +kernel)

def box23791_3_gram3 : Tree 12 := .split 0 0x0 1 2 (79786063214280) box23791_3_gram4 box23791_3_gram9
private theorem box23791_3_gram3_checked : box23791_3_gram3.checkToFrom row23791Orientation.signs (fun _ => false) box23791_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box23791_3_gram3_run box23791_3_gram3_left_eq box23791_3_gram3_right_eq box23791_3_gram4_checked box23791_3_gram9_checked

def box23791_3_gram1 : Tree 12 := .split 12 0x768171207395975370828061213073203210615221303210 0 7 (72642457728249) box23791_3_gram2 box23791_3_gram3
private theorem box23791_3_gram1_checked : box23791_3_gram1.checkToFrom row23791Orientation.signs (fun _ => false) box23791_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box23791_3_gram1_run box23791_3_gram1_left_eq box23791_3_gram1_right_eq box23791_3_gram2_checked box23791_3_gram3_checked

private def box23791_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_3_gram0_right.bind (run row23791Orientation.signs 4 0x2130321021303210))).map Grid.toRows)
private def box23791_3_gram10_run0 : Option (Grid 12) := box23791_3_gram10_run0Rows.map Grid.ofRows
private theorem box23791_3_gram10_run0_eq : (box23791_3_gram0_right.bind (run row23791Orientation.signs 4 0x2130321021303210)) = box23791_3_gram10_run0 := by decide +kernel

private theorem box23791_3_gram10_run : box23791_3_gram0_right.bind (run row23791Orientation.signs 4 0x2130321021303210) = box23791_3_gram10_run0 :=
  box23791_3_gram10_run0_eq

private def box23791_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_3_gram10_run0 0 0 0 7 (161057899314953) false).map Grid.toRows)
private def box23791_3_gram10_left : Option (Grid 12) := box23791_3_gram10_leftRows.map Grid.ofRows
private theorem box23791_3_gram10_left_eq : splitChild? row23791Orientation.signs box23791_3_gram10_run0 0 0 0 7 (161057899314953) false = box23791_3_gram10_left := by decide +kernel

private def box23791_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_3_gram10_run0 0 0 0 7 (161057899314953) true).map Grid.toRows)
private def box23791_3_gram10_right : Option (Grid 12) := box23791_3_gram10_rightRows.map Grid.ofRows
private theorem box23791_3_gram10_right_eq : splitChild? row23791Orientation.signs box23791_3_gram10_run0 0 0 0 7 (161057899314953) true = box23791_3_gram10_right := by decide +kernel

private theorem box23791_3_gram11_run : box23791_3_gram10_left.bind (run row23791Orientation.signs 0 0x0) = box23791_3_gram10_left :=
  run_from_zero row23791Orientation.signs 0 box23791_3_gram10_left

private def box23791_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_3_gram10_left 0 0 1 2 (79786063214280) false).map Grid.toRows)
private def box23791_3_gram11_left : Option (Grid 12) := box23791_3_gram11_leftRows.map Grid.ofRows
private theorem box23791_3_gram11_left_eq : splitChild? row23791Orientation.signs box23791_3_gram10_left 0 0 1 2 (79786063214280) false = box23791_3_gram11_left := by decide +kernel

private def box23791_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_3_gram10_left 0 0 1 2 (79786063214280) true).map Grid.toRows)
private def box23791_3_gram11_right : Option (Grid 12) := box23791_3_gram11_rightRows.map Grid.ofRows
private theorem box23791_3_gram11_right_eq : splitChild? row23791Orientation.signs box23791_3_gram10_left 0 0 1 2 (79786063214280) true = box23791_3_gram11_right := by decide +kernel

private def box23791_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_3_gram11_left.bind (run row23791Orientation.signs 32 0x8132826164328132648182613210b184b3826352615284328132826121603210b287615260528132826150212160605281327681876150217120612042103210))).map Grid.toRows)
private def box23791_3_gram12_run0 : Option (Grid 12) := box23791_3_gram12_run0Rows.map Grid.ofRows
private theorem box23791_3_gram12_run0_eq : (box23791_3_gram11_left.bind (run row23791Orientation.signs 32 0x8132826164328132648182613210b184b3826352615284328132826121603210b287615260528132826150212160605281327681876150217120612042103210)) = box23791_3_gram12_run0 := by decide +kernel

private theorem box23791_3_gram12_run : box23791_3_gram11_left.bind (run row23791Orientation.signs 32 0x8132826164328132648182613210b184b3826352615284328132826121603210b287615260528132826150212160605281327681876150217120612042103210) = box23791_3_gram12_run0 :=
  box23791_3_gram12_run0_eq

private def box23791_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_3_gram12_run0 0 0 0 7 (138954035589307) false).map Grid.toRows)
private def box23791_3_gram12_left : Option (Grid 12) := box23791_3_gram12_leftRows.map Grid.ofRows
private theorem box23791_3_gram12_left_eq : splitChild? row23791Orientation.signs box23791_3_gram12_run0 0 0 0 7 (138954035589307) false = box23791_3_gram12_left := by decide +kernel

private def box23791_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_3_gram12_run0 0 0 0 7 (138954035589307) true).map Grid.toRows)
private def box23791_3_gram12_right : Option (Grid 12) := box23791_3_gram12_rightRows.map Grid.ofRows
private theorem box23791_3_gram12_right_eq : splitChild? row23791Orientation.signs box23791_3_gram12_run0 0 0 0 7 (138954035589307) true = box23791_3_gram12_right := by decide +kernel

private def box23791_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_3_gram12_left.bind (run row23791Orientation.signs 6 0xb28787328761716076207320))).map Grid.toRows)
private def box23791_3_gram13_run0 : Option (Grid 12) := box23791_3_gram13_run0Rows.map Grid.ofRows
private theorem box23791_3_gram13_run0_eq : (box23791_3_gram12_left.bind (run row23791Orientation.signs 6 0xb28787328761716076207320)) = box23791_3_gram13_run0 := by decide +kernel

private theorem box23791_3_gram13_run : box23791_3_gram12_left.bind (run row23791Orientation.signs 6 0xb28787328761716076207320) = box23791_3_gram13_run0 :=
  box23791_3_gram13_run0_eq

private def box23791_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_3_gram13_run0 0 0 1 2 (65934115898709) false).map Grid.toRows)
private def box23791_3_gram13_left : Option (Grid 12) := box23791_3_gram13_leftRows.map Grid.ofRows
private theorem box23791_3_gram13_left_eq : splitChild? row23791Orientation.signs box23791_3_gram13_run0 0 0 1 2 (65934115898709) false = box23791_3_gram13_left := by decide +kernel

private def box23791_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_3_gram13_run0 0 0 1 2 (65934115898709) true).map Grid.toRows)
private def box23791_3_gram13_right : Option (Grid 12) := box23791_3_gram13_rightRows.map Grid.ofRows
private theorem box23791_3_gram13_right_eq : splitChild? row23791Orientation.signs box23791_3_gram13_run0 0 0 1 2 (65934115898709) true = box23791_3_gram13_right := by decide +kernel

private def box23791_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_3_gram13_left.bind (run row23791Orientation.signs 17 0x721071b4b1842153b18284328132b271746182613251762164215321712061204210))).map Grid.toRows)
private def box23791_3_gram14_run0 : Option (Grid 12) := box23791_3_gram14_run0Rows.map Grid.ofRows
private theorem box23791_3_gram14_run0_eq : (box23791_3_gram13_left.bind (run row23791Orientation.signs 17 0x721071b4b1842153b18284328132b271746182613251762164215321712061204210)) = box23791_3_gram14_run0 := by decide +kernel

private theorem box23791_3_gram14_run : box23791_3_gram13_left.bind (run row23791Orientation.signs 17 0x721071b4b1842153b18284328132b271746182613251762164215321712061204210) = box23791_3_gram14_run0 :=
  box23791_3_gram14_run0_eq

def box23791_3_gram14 : Tree 12 := .close 17 0x721071b4b1842153b18284328132b271746182613251762164215321712061204210
private theorem box23791_3_gram14_checked : box23791_3_gram14.checkToFrom row23791Orientation.signs (fun _ => false) box23791_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box23791_3_gram14_run (by decide +kernel)

private def box23791_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_3_gram13_right.bind (run row23791Orientation.signs 21 0x751071b4b184b182813282618421746076206410b273b382615260527532813282617321502171203210))).map Grid.toRows)
private def box23791_3_gram15_run0 : Option (Grid 12) := box23791_3_gram15_run0Rows.map Grid.ofRows
private theorem box23791_3_gram15_run0_eq : (box23791_3_gram13_right.bind (run row23791Orientation.signs 21 0x751071b4b184b182813282618421746076206410b273b382615260527532813282617321502171203210)) = box23791_3_gram15_run0 := by decide +kernel

private theorem box23791_3_gram15_run : box23791_3_gram13_right.bind (run row23791Orientation.signs 21 0x751071b4b184b182813282618421746076206410b273b382615260527532813282617321502171203210) = box23791_3_gram15_run0 :=
  box23791_3_gram15_run0_eq

def box23791_3_gram15 : Tree 12 := .close 21 0x751071b4b184b182813282618421746076206410b273b382615260527532813282617321502171203210
private theorem box23791_3_gram15_checked : box23791_3_gram15.checkToFrom row23791Orientation.signs (fun _ => false) box23791_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box23791_3_gram15_run (by decide +kernel)

def box23791_3_gram13 : Tree 12 := .split 6 0xb28787328761716076207320 1 2 (65934115898709) box23791_3_gram14 box23791_3_gram15
private theorem box23791_3_gram13_checked : box23791_3_gram13.checkToFrom row23791Orientation.signs (fun _ => false) box23791_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box23791_3_gram13_run box23791_3_gram13_left_eq box23791_3_gram13_right_eq box23791_3_gram14_checked box23791_3_gram15_checked

private def box23791_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_3_gram12_right.bind (run row23791Orientation.signs 32 0x7610617571b4b18484b2b182753274814281b27173517621716042b771b4b184b27384b2b382b182b2714231762173217460716042b771b4b184b27343b2b382b18284b176217460716042b7b273b382b182b271735176217160b27373517621716076207320))).map Grid.toRows)
private def box23791_3_gram16_run0 : Option (Grid 12) := box23791_3_gram16_run0Rows.map Grid.ofRows
private theorem box23791_3_gram16_run0_eq : (box23791_3_gram12_right.bind (run row23791Orientation.signs 32 0x7610617571b4b18484b2b182753274814281b27173517621716042b771b4b184b27384b2b382b182b2714231762173217460716042b771b4b184b27343b2b382b18284b176217460716042b7b273b382b182b271735176217160b27373517621716076207320)) = box23791_3_gram16_run0 := by decide +kernel

private def box23791_3_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_3_gram16_run0.bind (run row23791Orientation.signs 19 0x7610617571b4b18484b2b182753274814281b27173517621716042b771b4b184b27384b2b382))).map Grid.toRows)
private def box23791_3_gram16_run32 : Option (Grid 12) := box23791_3_gram16_run32Rows.map Grid.ofRows
private theorem box23791_3_gram16_run32_eq : (box23791_3_gram16_run0.bind (run row23791Orientation.signs 19 0x7610617571b4b18484b2b182753274814281b27173517621716042b771b4b184b27384b2b382)) = box23791_3_gram16_run32 := by decide +kernel

private theorem box23791_3_gram16_run : box23791_3_gram12_right.bind (run row23791Orientation.signs 51 0x7610617571b4b18484b2b182753274814281b27173517621716042b771b4b184b27384b2b382b182b2714231762173217460716042b771b4b184b27343b2b382b18284b176217460716042b7b273b382b182b271735176217160b27373517621716076207320) = box23791_3_gram16_run32 :=
  run_from_eq row23791Orientation.signs 32 19 0x7610617571b4b18484b2b182753274814281b27173517621716042b771b4b184b27384b2b382b182b2714231762173217460716042b771b4b184b27343b2b382b18284b176217460716042b7b273b382b182b271735176217160b27373517621716076207320 box23791_3_gram16_run0_eq (box23791_3_gram16_run32_eq)

def box23791_3_gram16 : Tree 12 := .close 51 0x7610617571b4b18484b2b182753274814281b27173517621716042b771b4b184b27384b2b382b182b2714231762173217460716042b771b4b184b27343b2b382b18284b176217460716042b7b273b382b182b271735176217160b27373517621716076207320
private theorem box23791_3_gram16_checked : box23791_3_gram16.checkToFrom row23791Orientation.signs (fun _ => false) box23791_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box23791_3_gram16_run (by decide +kernel)

def box23791_3_gram12 : Tree 12 := .split 32 0x8132826164328132648182613210b184b3826352615284328132826121603210b287615260528132826150212160605281327681876150217120612042103210 0 7 (138954035589307) box23791_3_gram13 box23791_3_gram16
private theorem box23791_3_gram12_checked : box23791_3_gram12.checkToFrom row23791Orientation.signs (fun _ => false) box23791_3_gram11_left = true :=
  Tree.checkToFrom_split_eq box23791_3_gram12_run box23791_3_gram12_left_eq box23791_3_gram12_right_eq box23791_3_gram13_checked box23791_3_gram16_checked

private def box23791_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_3_gram11_right.bind (run row23791Orientation.signs 32 0x94a797a497537382753287b1748182619431748071203210b18484b243b2b382b182916261528732923142315321213042b79283b27387b243b2b38291624281826180614251b273b382843281325481826142519231321091869283b2739863b3826352615285328132548185618261732191602130732071203210b28761526052813287215021213071203210))).map Grid.toRows)
private def box23791_3_gram17_run0 : Option (Grid 12) := box23791_3_gram17_run0Rows.map Grid.ofRows
private theorem box23791_3_gram17_run0_eq : (box23791_3_gram11_right.bind (run row23791Orientation.signs 32 0x94a797a497537382753287b1748182619431748071203210b18484b243b2b382b182916261528732923142315321213042b79283b27387b243b2b38291624281826180614251b273b382843281325481826142519231321091869283b2739863b3826352615285328132548185618261732191602130732071203210b28761526052813287215021213071203210)) = box23791_3_gram17_run0 := by decide +kernel

private def box23791_3_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_3_gram17_run0.bind (run row23791Orientation.signs 32 0x94a797a497537382753287b1748182619431748071203210b18484b243b2b382b182916261528732923142315321213042b79283b27387b243b2b38291624281826180614251b273b38284328132))).map Grid.toRows)
private def box23791_3_gram17_run32 : Option (Grid 12) := box23791_3_gram17_run32Rows.map Grid.ofRows
private theorem box23791_3_gram17_run32_eq : (box23791_3_gram17_run0.bind (run row23791Orientation.signs 32 0x94a797a497537382753287b1748182619431748071203210b18484b243b2b382b182916261528732923142315321213042b79283b27387b243b2b38291624281826180614251b273b38284328132)) = box23791_3_gram17_run32 := by decide +kernel

private def box23791_3_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_3_gram17_run32.bind (run row23791Orientation.signs 7 0x94a797a497537382753287b17481))).map Grid.toRows)
private def box23791_3_gram17_run64 : Option (Grid 12) := box23791_3_gram17_run64Rows.map Grid.ofRows
private theorem box23791_3_gram17_run64_eq : (box23791_3_gram17_run32.bind (run row23791Orientation.signs 7 0x94a797a497537382753287b17481)) = box23791_3_gram17_run64 := by decide +kernel

private theorem box23791_3_gram17_run : box23791_3_gram11_right.bind (run row23791Orientation.signs 71 0x94a797a497537382753287b1748182619431748071203210b18484b243b2b382b182916261528732923142315321213042b79283b27387b243b2b38291624281826180614251b273b382843281325481826142519231321091869283b2739863b3826352615285328132548185618261732191602130732071203210b28761526052813287215021213071203210) = box23791_3_gram17_run64 :=
  run_from_eq row23791Orientation.signs 32 39 0x94a797a497537382753287b1748182619431748071203210b18484b243b2b382b182916261528732923142315321213042b79283b27387b243b2b38291624281826180614251b273b382843281325481826142519231321091869283b2739863b3826352615285328132548185618261732191602130732071203210b28761526052813287215021213071203210 box23791_3_gram17_run0_eq (run_from_eq row23791Orientation.signs 32 7 0x94a797a497537382753287b1748182619431748071203210b18484b243b2b382b182916261528732923142315321213042b79283b27387b243b2b38291624281826180614251b273b38284328132 box23791_3_gram17_run32_eq (box23791_3_gram17_run64_eq))

def box23791_3_gram17 : Tree 12 := .close 71 0x94a797a497537382753287b1748182619431748071203210b18484b243b2b382b182916261528732923142315321213042b79283b27387b243b2b38291624281826180614251b273b382843281325481826142519231321091869283b2739863b3826352615285328132548185618261732191602130732071203210b28761526052813287215021213071203210
private theorem box23791_3_gram17_checked : box23791_3_gram17.checkToFrom row23791Orientation.signs (fun _ => false) box23791_3_gram11_right = true :=
  Tree.checkToFrom_close_eq box23791_3_gram17_run (by decide +kernel)

def box23791_3_gram11 : Tree 12 := .split 0 0x0 1 2 (79786063214280) box23791_3_gram12 box23791_3_gram17
private theorem box23791_3_gram11_checked : box23791_3_gram11.checkToFrom row23791Orientation.signs (fun _ => false) box23791_3_gram10_left = true :=
  Tree.checkToFrom_split_eq box23791_3_gram11_run box23791_3_gram11_left_eq box23791_3_gram11_right_eq box23791_3_gram12_checked box23791_3_gram17_checked

private theorem box23791_3_gram18_run : box23791_3_gram10_right.bind (run row23791Orientation.signs 0 0x0) = box23791_3_gram10_right :=
  run_from_zero row23791Orientation.signs 0 box23791_3_gram10_right

private def box23791_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_3_gram10_right 0 0 1 2 (79786063214280) false).map Grid.toRows)
private def box23791_3_gram18_left : Option (Grid 12) := box23791_3_gram18_leftRows.map Grid.ofRows
private theorem box23791_3_gram18_left_eq : splitChild? row23791Orientation.signs box23791_3_gram10_right 0 0 1 2 (79786063214280) false = box23791_3_gram18_left := by decide +kernel

private def box23791_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_3_gram10_right 0 0 1 2 (79786063214280) true).map Grid.toRows)
private def box23791_3_gram18_right : Option (Grid 12) := box23791_3_gram18_rightRows.map Grid.ofRows
private theorem box23791_3_gram18_right_eq : splitChild? row23791Orientation.signs box23791_3_gram10_right 0 0 1 2 (79786063214280) true = box23791_3_gram18_right := by decide +kernel

private def box23791_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_3_gram18_left.bind (run row23791Orientation.signs 32 0x42b7b184b18284b1b271b184b182803284b1b27182618061b18281326481b27182617160b1828132826176218132716021603210b287b184986363526152605287618261762184215321502171602160605281328261762150217120612042103210))).map Grid.toRows)
private def box23791_3_gram19_run0 : Option (Grid 12) := box23791_3_gram19_run0Rows.map Grid.ofRows
private theorem box23791_3_gram19_run0_eq : (box23791_3_gram18_left.bind (run row23791Orientation.signs 32 0x42b7b184b18284b1b271b184b182803284b1b27182618061b18281326481b27182617160b1828132826176218132716021603210b287b184986363526152605287618261762184215321502171602160605281328261762150217120612042103210)) = box23791_3_gram19_run0 := by decide +kernel

private def box23791_3_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_3_gram19_run0.bind (run row23791Orientation.signs 17 0x42b7b184b18284b1b271b184b182803284b1b27182618061b18281326481b2718261))).map Grid.toRows)
private def box23791_3_gram19_run32 : Option (Grid 12) := box23791_3_gram19_run32Rows.map Grid.ofRows
private theorem box23791_3_gram19_run32_eq : (box23791_3_gram19_run0.bind (run row23791Orientation.signs 17 0x42b7b184b18284b1b271b184b182803284b1b27182618061b18281326481b2718261)) = box23791_3_gram19_run32 := by decide +kernel

private theorem box23791_3_gram19_run : box23791_3_gram18_left.bind (run row23791Orientation.signs 49 0x42b7b184b18284b1b271b184b182803284b1b27182618061b18281326481b27182617160b1828132826176218132716021603210b287b184986363526152605287618261762184215321502171602160605281328261762150217120612042103210) = box23791_3_gram19_run32 :=
  run_from_eq row23791Orientation.signs 32 17 0x42b7b184b18284b1b271b184b182803284b1b27182618061b18281326481b27182617160b1828132826176218132716021603210b287b184986363526152605287618261762184215321502171602160605281328261762150217120612042103210 box23791_3_gram19_run0_eq (box23791_3_gram19_run32_eq)

private def box23791_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_3_gram19_run32 0 0 0 7 (183161763040599) false).map Grid.toRows)
private def box23791_3_gram19_left : Option (Grid 12) := box23791_3_gram19_leftRows.map Grid.ofRows
private theorem box23791_3_gram19_left_eq : splitChild? row23791Orientation.signs box23791_3_gram19_run32 0 0 0 7 (183161763040599) false = box23791_3_gram19_left := by decide +kernel

private def box23791_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_3_gram19_run32 0 0 0 7 (183161763040599) true).map Grid.toRows)
private def box23791_3_gram19_right : Option (Grid 12) := box23791_3_gram19_rightRows.map Grid.ofRows
private theorem box23791_3_gram19_right_eq : splitChild? row23791Orientation.signs box23791_3_gram19_run32 0 0 0 7 (183161763040599) true = box23791_3_gram19_right := by decide +kernel

private def box23791_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_3_gram19_left.bind (run row23791Orientation.signs 32 0x74a994a797a47461762164909760946094a771b4b18484b2b18264b1b681748164814281b271876176216490948097607160b18487b284b2b18284b1b27142317621716042b7b18443b2b382b18284b1b27176217160))).map Grid.toRows)
private def box23791_3_gram20_run0 : Option (Grid 12) := box23791_3_gram20_run0Rows.map Grid.ofRows
private theorem box23791_3_gram20_run0_eq : (box23791_3_gram19_left.bind (run row23791Orientation.signs 32 0x74a994a797a47461762164909760946094a771b4b18484b2b18264b1b681748164814281b271876176216490948097607160b18487b284b2b18284b1b27142317621716042b7b18443b2b382b18284b1b27176217160)) = box23791_3_gram20_run0 := by decide +kernel

private def box23791_3_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_3_gram20_run0.bind (run row23791Orientation.signs 11 0x74a994a797a47461762164909760946094a771b4b184))).map Grid.toRows)
private def box23791_3_gram20_run32 : Option (Grid 12) := box23791_3_gram20_run32Rows.map Grid.ofRows
private theorem box23791_3_gram20_run32_eq : (box23791_3_gram20_run0.bind (run row23791Orientation.signs 11 0x74a994a797a47461762164909760946094a771b4b184)) = box23791_3_gram20_run32 := by decide +kernel

private theorem box23791_3_gram20_run : box23791_3_gram19_left.bind (run row23791Orientation.signs 43 0x74a994a797a47461762164909760946094a771b4b18484b2b18264b1b681748164814281b271876176216490948097607160b18487b284b2b18284b1b27142317621716042b7b18443b2b382b18284b1b27176217160) = box23791_3_gram20_run32 :=
  run_from_eq row23791Orientation.signs 32 11 0x74a994a797a47461762164909760946094a771b4b18484b2b18264b1b681748164814281b271876176216490948097607160b18487b284b2b18284b1b27142317621716042b7b18443b2b382b18284b1b27176217160 box23791_3_gram20_run0_eq (box23791_3_gram20_run32_eq)

def box23791_3_gram20 : Tree 12 := .close 43 0x74a994a797a47461762164909760946094a771b4b18484b2b18264b1b681748164814281b271876176216490948097607160b18487b284b2b18284b1b27142317621716042b7b18443b2b382b18284b1b27176217160
private theorem box23791_3_gram20_checked : box23791_3_gram20.checkToFrom row23791Orientation.signs (fun _ => false) box23791_3_gram19_left = true :=
  Tree.checkToFrom_close_eq box23791_3_gram20_run (by decide +kernel)

private def box23791_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_3_gram19_right.bind (run row23791Orientation.signs 19 0xb072b28182b7b087b18487b284b2813284b1b2718721716082b7b182b2718761b06176217160))).map Grid.toRows)
private def box23791_3_gram21_run0 : Option (Grid 12) := box23791_3_gram21_run0Rows.map Grid.ofRows
private theorem box23791_3_gram21_run0_eq : (box23791_3_gram19_right.bind (run row23791Orientation.signs 19 0xb072b28182b7b087b18487b284b2813284b1b2718721716082b7b182b2718761b06176217160)) = box23791_3_gram21_run0 := by decide +kernel

private theorem box23791_3_gram21_run : box23791_3_gram19_right.bind (run row23791Orientation.signs 19 0xb072b28182b7b087b18487b284b2813284b1b2718721716082b7b182b2718761b06176217160) = box23791_3_gram21_run0 :=
  box23791_3_gram21_run0_eq

def box23791_3_gram21 : Tree 12 := .close 19 0xb072b28182b7b087b18487b284b2813284b1b2718721716082b7b182b2718761b06176217160
private theorem box23791_3_gram21_checked : box23791_3_gram21.checkToFrom row23791Orientation.signs (fun _ => false) box23791_3_gram19_right = true :=
  Tree.checkToFrom_close_eq box23791_3_gram21_run (by decide +kernel)

def box23791_3_gram19 : Tree 12 := .split 49 0x42b7b184b18284b1b271b184b182803284b1b27182618061b18281326481b27182617160b1828132826176218132716021603210b287b184986363526152605287618261762184215321502171602160605281328261762150217120612042103210 0 7 (183161763040599) box23791_3_gram20 box23791_3_gram21
private theorem box23791_3_gram19_checked : box23791_3_gram19.checkToFrom row23791Orientation.signs (fun _ => false) box23791_3_gram18_left = true :=
  Tree.checkToFrom_split_eq box23791_3_gram19_run box23791_3_gram19_left_eq box23791_3_gram19_right_eq box23791_3_gram20_checked box23791_3_gram21_checked

private def box23791_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_3_gram18_right.bind (run row23791Orientation.signs 32 0x8641649094a781b497a4975384b27382b1824281846174618261406176215321649094607120321042b7b27387b284b2b382738261526052813264b1b6816481428182615021649094802130b184b273986387b284b2b382b1826352615260528132803284b164814281826142513210b184b273b382b1828132548182617321213071203210b273b382615285328132826173215021213071203210b287615287328132872173212130732071203210))).map Grid.toRows)
private def box23791_3_gram22_run0 : Option (Grid 12) := box23791_3_gram22_run0Rows.map Grid.ofRows
private theorem box23791_3_gram22_run0_eq : (box23791_3_gram18_right.bind (run row23791Orientation.signs 32 0x8641649094a781b497a4975384b27382b1824281846174618261406176215321649094607120321042b7b27387b284b2b382738261526052813264b1b6816481428182615021649094802130b184b273986387b284b2b382b1826352615260528132803284b164814281826142513210b184b273b382b1828132548182617321213071203210b273b382615285328132826173215021213071203210b287615287328132872173212130732071203210)) = box23791_3_gram22_run0 := by decide +kernel

private def box23791_3_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_3_gram22_run0.bind (run row23791Orientation.signs 32 0x8641649094a781b497a4975384b27382b1824281846174618261406176215321649094607120321042b7b27387b284b2b382738261526052813264b1b6816481428182615021649094802130b184b273986387b284b2b382b1826352615260528132803284b164814281826142513210))).map Grid.toRows)
private def box23791_3_gram22_run32 : Option (Grid 12) := box23791_3_gram22_run32Rows.map Grid.ofRows
private theorem box23791_3_gram22_run32_eq : (box23791_3_gram22_run0.bind (run row23791Orientation.signs 32 0x8641649094a781b497a4975384b27382b1824281846174618261406176215321649094607120321042b7b27387b284b2b382738261526052813264b1b6816481428182615021649094802130b184b273986387b284b2b382b1826352615260528132803284b164814281826142513210)) = box23791_3_gram22_run32 := by decide +kernel

private def box23791_3_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_3_gram22_run32.bind (run row23791Orientation.signs 24 0x8641649094a781b497a4975384b27382b1824281846174618261406176215321649094607120321042b7b27387b284b2))).map Grid.toRows)
private def box23791_3_gram22_run64 : Option (Grid 12) := box23791_3_gram22_run64Rows.map Grid.ofRows
private theorem box23791_3_gram22_run64_eq : (box23791_3_gram22_run32.bind (run row23791Orientation.signs 24 0x8641649094a781b497a4975384b27382b1824281846174618261406176215321649094607120321042b7b27387b284b2)) = box23791_3_gram22_run64 := by decide +kernel

private theorem box23791_3_gram22_run : box23791_3_gram18_right.bind (run row23791Orientation.signs 88 0x8641649094a781b497a4975384b27382b1824281846174618261406176215321649094607120321042b7b27387b284b2b382738261526052813264b1b6816481428182615021649094802130b184b273986387b284b2b382b1826352615260528132803284b164814281826142513210b184b273b382b1828132548182617321213071203210b273b382615285328132826173215021213071203210b287615287328132872173212130732071203210) = box23791_3_gram22_run64 :=
  run_from_eq row23791Orientation.signs 32 56 0x8641649094a781b497a4975384b27382b1824281846174618261406176215321649094607120321042b7b27387b284b2b382738261526052813264b1b6816481428182615021649094802130b184b273986387b284b2b382b1826352615260528132803284b164814281826142513210b184b273b382b1828132548182617321213071203210b273b382615285328132826173215021213071203210b287615287328132872173212130732071203210 box23791_3_gram22_run0_eq (run_from_eq row23791Orientation.signs 32 24 0x8641649094a781b497a4975384b27382b1824281846174618261406176215321649094607120321042b7b27387b284b2b382738261526052813264b1b6816481428182615021649094802130b184b273986387b284b2b382b1826352615260528132803284b164814281826142513210 box23791_3_gram22_run32_eq (box23791_3_gram22_run64_eq))

def box23791_3_gram22 : Tree 12 := .close 88 0x8641649094a781b497a4975384b27382b1824281846174618261406176215321649094607120321042b7b27387b284b2b382738261526052813264b1b6816481428182615021649094802130b184b273986387b284b2b382b1826352615260528132803284b164814281826142513210b184b273b382b1828132548182617321213071203210b273b382615285328132826173215021213071203210b287615287328132872173212130732071203210
private theorem box23791_3_gram22_checked : box23791_3_gram22.checkToFrom row23791Orientation.signs (fun _ => false) box23791_3_gram18_right = true :=
  Tree.checkToFrom_close_eq box23791_3_gram22_run (by decide +kernel)

def box23791_3_gram18 : Tree 12 := .split 0 0x0 1 2 (79786063214280) box23791_3_gram19 box23791_3_gram22
private theorem box23791_3_gram18_checked : box23791_3_gram18.checkToFrom row23791Orientation.signs (fun _ => false) box23791_3_gram10_right = true :=
  Tree.checkToFrom_split_eq box23791_3_gram18_run box23791_3_gram18_left_eq box23791_3_gram18_right_eq box23791_3_gram19_checked box23791_3_gram22_checked

def box23791_3_gram10 : Tree 12 := .split 4 0x2130321021303210 0 7 (161057899314953) box23791_3_gram11 box23791_3_gram18
private theorem box23791_3_gram10_checked : box23791_3_gram10.checkToFrom row23791Orientation.signs (fun _ => false) box23791_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box23791_3_gram10_run box23791_3_gram10_left_eq box23791_3_gram10_right_eq box23791_3_gram11_checked box23791_3_gram18_checked

def box23791_3_gram0 : Tree 12 := .split 3 0x738221602130 0 7 (116850171863661) box23791_3_gram1 box23791_3_gram10
private theorem box23791_3_gram0_checked : box23791_3_gram0.checkToFrom row23791Orientation.signs (fun _ => false) box23791_3_start = true :=
  Tree.checkToFrom_split_eq box23791_3_gram0_run box23791_3_gram0_left_eq box23791_3_gram0_right_eq box23791_3_gram1_checked box23791_3_gram10_checked

def box23791_3 : CoherenceTree 12 := .box box23791_3_gram0

theorem box23791_3_checked : box23791_3.withAngles row23791Pattern row23791Orientation.signs row23791Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23791Pattern) (s := row23791Orientation.signs) (cuts := row23791Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box23791_3_gram0)
    box23791_3_start_eq box23791_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
