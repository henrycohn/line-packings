module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box06.Bounds

/-! # Gram checks for row 23791 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23791_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_6_gram0_left.bind (run row23791Orientation.signs 9 0x708280612130321061522130321021303210))).map Grid.toRows)
private def box23791_6_gram1_run0 : Option (Grid 12) := box23791_6_gram1_run0Rows.map Grid.ofRows
private theorem box23791_6_gram1_run0_eq : (box23791_6_gram0_left.bind (run row23791Orientation.signs 9 0x708280612130321061522130321021303210)) = box23791_6_gram1_run0 := by decide +kernel

private theorem box23791_6_gram1_run : box23791_6_gram0_left.bind (run row23791Orientation.signs 9 0x708280612130321061522130321021303210) = box23791_6_gram1_run0 :=
  box23791_6_gram1_run0_eq

private def box23791_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_6_gram1_run0 0 0 0 7 (76222107527782) false).map Grid.toRows)
private def box23791_6_gram1_left : Option (Grid 12) := box23791_6_gram1_leftRows.map Grid.ofRows
private theorem box23791_6_gram1_left_eq : splitChild? row23791Orientation.signs box23791_6_gram1_run0 0 0 0 7 (76222107527782) false = box23791_6_gram1_left := by decide +kernel

private def box23791_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_6_gram1_run0 0 0 0 7 (76222107527782) true).map Grid.toRows)
private def box23791_6_gram1_right : Option (Grid 12) := box23791_6_gram1_rightRows.map Grid.ofRows
private theorem box23791_6_gram1_right_eq : splitChild? row23791Orientation.signs box23791_6_gram1_run0 0 0 0 7 (76222107527782) true = box23791_6_gram1_right := by decide +kernel

private def box23791_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_6_gram1_left.bind (run row23791Orientation.signs 28 0xa051a541a031a3905470a160a140a697a597a076a5627562506297607620a697a2979276a072607250727062769097607681975076207120))).map Grid.toRows)
private def box23791_6_gram2_run0 : Option (Grid 12) := box23791_6_gram2_run0Rows.map Grid.ofRows
private theorem box23791_6_gram2_run0_eq : (box23791_6_gram1_left.bind (run row23791Orientation.signs 28 0xa051a541a031a3905470a160a140a697a597a076a5627562506297607620a697a2979276a072607250727062769097607681975076207120)) = box23791_6_gram2_run0 := by decide +kernel

private theorem box23791_6_gram2_run : box23791_6_gram1_left.bind (run row23791Orientation.signs 28 0xa051a541a031a3905470a160a140a697a597a076a5627562506297607620a697a2979276a072607250727062769097607681975076207120) = box23791_6_gram2_run0 :=
  box23791_6_gram2_run0_eq

def box23791_6_gram2 : Tree 12 := .close 28 0xa051a541a031a3905470a160a140a697a597a076a5627562506297607620a697a2979276a072607250727062769097607681975076207120
private theorem box23791_6_gram2_checked : box23791_6_gram2.checkToFrom row23791Orientation.signs (fun _ => false) box23791_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box23791_6_gram2_run (by decide +kernel)

private theorem box23791_6_gram3_run : box23791_6_gram1_right.bind (run row23791Orientation.signs 0 0x0) = box23791_6_gram1_right :=
  run_from_zero row23791Orientation.signs 0 box23791_6_gram1_right

private def box23791_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_6_gram1_right 0 0 1 2 (82171175363008) false).map Grid.toRows)
private def box23791_6_gram3_left : Option (Grid 12) := box23791_6_gram3_leftRows.map Grid.ofRows
private theorem box23791_6_gram3_left_eq : splitChild? row23791Orientation.signs box23791_6_gram1_right 0 0 1 2 (82171175363008) false = box23791_6_gram3_left := by decide +kernel

private def box23791_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_6_gram1_right 0 0 1 2 (82171175363008) true).map Grid.toRows)
private def box23791_6_gram3_right : Option (Grid 12) := box23791_6_gram3_rightRows.map Grid.ofRows
private theorem box23791_6_gram3_right_eq : splitChild? row23791Orientation.signs box23791_6_gram1_right 0 0 1 2 (82171175363008) true = box23791_6_gram3_right := by decide +kernel

private def box23791_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_6_gram3_left.bind (run row23791Orientation.signs 21 0x928398636352605281328032648182619160321081328261806153215021216060528132502161203210))).map Grid.toRows)
private def box23791_6_gram4_run0 : Option (Grid 12) := box23791_6_gram4_run0Rows.map Grid.ofRows
private theorem box23791_6_gram4_run0_eq : (box23791_6_gram3_left.bind (run row23791Orientation.signs 21 0x928398636352605281328032648182619160321081328261806153215021216060528132502161203210)) = box23791_6_gram4_run0 := by decide +kernel

private theorem box23791_6_gram4_run : box23791_6_gram3_left.bind (run row23791Orientation.signs 21 0x928398636352605281328032648182619160321081328261806153215021216060528132502161203210) = box23791_6_gram4_run0 :=
  box23791_6_gram4_run0_eq

private def box23791_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_6_gram4_run0 0 0 0 7 (97914071947015) false).map Grid.toRows)
private def box23791_6_gram4_left : Option (Grid 12) := box23791_6_gram4_leftRows.map Grid.ofRows
private theorem box23791_6_gram4_left_eq : splitChild? row23791Orientation.signs box23791_6_gram4_run0 0 0 0 7 (97914071947015) false = box23791_6_gram4_left := by decide +kernel

private def box23791_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_6_gram4_run0 0 0 0 7 (97914071947015) true).map Grid.toRows)
private def box23791_6_gram4_right : Option (Grid 12) := box23791_6_gram4_rightRows.map Grid.ofRows
private theorem box23791_6_gram4_right_eq : splitChild? row23791Orientation.signs box23791_6_gram4_run0 0 0 0 7 (97914071947015) true = box23791_6_gram4_right := by decide +kernel

private def box23791_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_6_gram4_left.bind (run row23791Orientation.signs 15 0x5470753273956470b2876481438187617690847097608720762073207120))).map Grid.toRows)
private def box23791_6_gram5_run0 : Option (Grid 12) := box23791_6_gram5_run0Rows.map Grid.ofRows
private theorem box23791_6_gram5_run0_eq : (box23791_6_gram4_left.bind (run row23791Orientation.signs 15 0x5470753273956470b2876481438187617690847097608720762073207120)) = box23791_6_gram5_run0 := by decide +kernel

private theorem box23791_6_gram5_run : box23791_6_gram4_left.bind (run row23791Orientation.signs 15 0x5470753273956470b2876481438187617690847097608720762073207120) = box23791_6_gram5_run0 :=
  box23791_6_gram5_run0_eq

private def box23791_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_6_gram5_run0 0 0 1 2 (68622284221904) false).map Grid.toRows)
private def box23791_6_gram5_left : Option (Grid 12) := box23791_6_gram5_leftRows.map Grid.ofRows
private theorem box23791_6_gram5_left_eq : splitChild? row23791Orientation.signs box23791_6_gram5_run0 0 0 1 2 (68622284221904) false = box23791_6_gram5_left := by decide +kernel

private def box23791_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_6_gram5_run0 0 0 1 2 (68622284221904) true).map Grid.toRows)
private def box23791_6_gram5_right : Option (Grid 12) := box23791_6_gram5_rightRows.map Grid.ofRows
private theorem box23791_6_gram5_right_eq : splitChild? row23791Orientation.signs box23791_6_gram5_run0 0 0 1 2 (68622284221904) true = box23791_6_gram5_right := by decide +kernel

private def box23791_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_6_gram5_left.bind (run row23791Orientation.signs 19 0x751071b4b184b182753284327432813282614261735143513251532150212160712061204210))).map Grid.toRows)
private def box23791_6_gram6_run0 : Option (Grid 12) := box23791_6_gram6_run0Rows.map Grid.ofRows
private theorem box23791_6_gram6_run0_eq : (box23791_6_gram5_left.bind (run row23791Orientation.signs 19 0x751071b4b184b182753284327432813282614261735143513251532150212160712061204210)) = box23791_6_gram6_run0 := by decide +kernel

private theorem box23791_6_gram6_run : box23791_6_gram5_left.bind (run row23791Orientation.signs 19 0x751071b4b184b182753284327432813282614261735143513251532150212160712061204210) = box23791_6_gram6_run0 :=
  box23791_6_gram6_run0_eq

def box23791_6_gram6 : Tree 12 := .close 19 0x751071b4b184b182753284327432813282614261735143513251532150212160712061204210
private theorem box23791_6_gram6_checked : box23791_6_gram6.checkToFrom row23791Orientation.signs (fun _ => false) box23791_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box23791_6_gram6_run (by decide +kernel)

private def box23791_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_6_gram5_right.bind (run row23791Orientation.signs 32 0x7021217071a991a7a1979186a17671a47453a1829762753281324371826143519231a860a697a297a8969186a076739571b4b1849283b182a072976295629162753284327432813280324381826142618061425192315470746076206410a697a297b2879186739592839863975391626352615260528732753281328261923153215021732071203210))).map Grid.toRows)
private def box23791_6_gram7_run0 : Option (Grid 12) := box23791_6_gram7_run0Rows.map Grid.ofRows
private theorem box23791_6_gram7_run0_eq : (box23791_6_gram5_right.bind (run row23791Orientation.signs 32 0x7021217071a991a7a1979186a17671a47453a1829762753281324371826143519231a860a697a297a8969186a076739571b4b1849283b182a072976295629162753284327432813280324381826142618061425192315470746076206410a697a297b2879186739592839863975391626352615260528732753281328261923153215021732071203210)) = box23791_6_gram7_run0 := by decide +kernel

private def box23791_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_6_gram7_run0.bind (run row23791Orientation.signs 32 0x7021217071a991a7a1979186a17671a47453a1829762753281324371826143519231a860a697a297a8969186a076739571b4b1849283b182a07297629562916275328432743281328032))).map Grid.toRows)
private def box23791_6_gram7_run32 : Option (Grid 12) := box23791_6_gram7_run32Rows.map Grid.ofRows
private theorem box23791_6_gram7_run32_eq : (box23791_6_gram7_run0.bind (run row23791Orientation.signs 32 0x7021217071a991a7a1979186a17671a47453a1829762753281324371826143519231a860a697a297a8969186a076739571b4b1849283b182a07297629562916275328432743281328032)) = box23791_6_gram7_run32 := by decide +kernel

private def box23791_6_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_6_gram7_run32.bind (run row23791Orientation.signs 5 0x7021217071a991a7a197))).map Grid.toRows)
private def box23791_6_gram7_run64 : Option (Grid 12) := box23791_6_gram7_run64Rows.map Grid.ofRows
private theorem box23791_6_gram7_run64_eq : (box23791_6_gram7_run32.bind (run row23791Orientation.signs 5 0x7021217071a991a7a197)) = box23791_6_gram7_run64 := by decide +kernel

private theorem box23791_6_gram7_run : box23791_6_gram5_right.bind (run row23791Orientation.signs 69 0x7021217071a991a7a1979186a17671a47453a1829762753281324371826143519231a860a697a297a8969186a076739571b4b1849283b182a072976295629162753284327432813280324381826142618061425192315470746076206410a697a297b2879186739592839863975391626352615260528732753281328261923153215021732071203210) = box23791_6_gram7_run64 :=
  run_from_eq row23791Orientation.signs 32 37 0x7021217071a991a7a1979186a17671a47453a1829762753281324371826143519231a860a697a297a8969186a076739571b4b1849283b182a072976295629162753284327432813280324381826142618061425192315470746076206410a697a297b2879186739592839863975391626352615260528732753281328261923153215021732071203210 box23791_6_gram7_run0_eq (run_from_eq row23791Orientation.signs 32 5 0x7021217071a991a7a1979186a17671a47453a1829762753281324371826143519231a860a697a297a8969186a076739571b4b1849283b182a07297629562916275328432743281328032 box23791_6_gram7_run32_eq (box23791_6_gram7_run64_eq))

def box23791_6_gram7 : Tree 12 := .close 69 0x7021217071a991a7a1979186a17671a47453a1829762753281324371826143519231a860a697a297a8969186a076739571b4b1849283b182a072976295629162753284327432813280324381826142618061425192315470746076206410a697a297b2879186739592839863975391626352615260528732753281328261923153215021732071203210
private theorem box23791_6_gram7_checked : box23791_6_gram7.checkToFrom row23791Orientation.signs (fun _ => false) box23791_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box23791_6_gram7_run (by decide +kernel)

def box23791_6_gram5 : Tree 12 := .split 15 0x5470753273956470b2876481438187617690847097608720762073207120 1 2 (68622284221904) box23791_6_gram6 box23791_6_gram7
private theorem box23791_6_gram5_checked : box23791_6_gram5.checkToFrom row23791Orientation.signs (fun _ => false) box23791_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box23791_6_gram5_run box23791_6_gram5_left_eq box23791_6_gram5_right_eq box23791_6_gram6_checked box23791_6_gram7_checked

private def box23791_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_6_gram4_right.bind (run row23791Orientation.signs 1 0x7620))).map Grid.toRows)
private def box23791_6_gram8_run0 : Option (Grid 12) := box23791_6_gram8_run0Rows.map Grid.ofRows
private theorem box23791_6_gram8_run0_eq : (box23791_6_gram4_right.bind (run row23791Orientation.signs 1 0x7620)) = box23791_6_gram8_run0 := by decide +kernel

private theorem box23791_6_gram8_run : box23791_6_gram4_right.bind (run row23791Orientation.signs 1 0x7620) = box23791_6_gram8_run0 :=
  box23791_6_gram8_run0_eq

private def box23791_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_6_gram8_run0 0 0 1 2 (68622284221904) false).map Grid.toRows)
private def box23791_6_gram8_left : Option (Grid 12) := box23791_6_gram8_leftRows.map Grid.ofRows
private theorem box23791_6_gram8_left_eq : splitChild? row23791Orientation.signs box23791_6_gram8_run0 0 0 1 2 (68622284221904) false = box23791_6_gram8_left := by decide +kernel

private def box23791_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_6_gram8_run0 0 0 1 2 (68622284221904) true).map Grid.toRows)
private def box23791_6_gram8_right : Option (Grid 12) := box23791_6_gram8_rightRows.map Grid.ofRows
private theorem box23791_6_gram8_right_eq : splitChild? row23791Orientation.signs box23791_6_gram8_run0 0 0 1 2 (68622284221904) true = box23791_6_gram8_right := by decide +kernel

private def box23791_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_6_gram8_left.bind (run row23791Orientation.signs 32 0x2170716021607620761071b4b184b182605284328132847187618261502174607160216076206410b287605287328132876182613251502121607320712061204210))).map Grid.toRows)
private def box23791_6_gram9_run0 : Option (Grid 12) := box23791_6_gram9_run0Rows.map Grid.ofRows
private theorem box23791_6_gram9_run0_eq : (box23791_6_gram8_left.bind (run row23791Orientation.signs 32 0x2170716021607620761071b4b184b182605284328132847187618261502174607160216076206410b287605287328132876182613251502121607320712061204210)) = box23791_6_gram9_run0 := by decide +kernel

private def box23791_6_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_6_gram9_run0.bind (run row23791Orientation.signs 1 0x2170))).map Grid.toRows)
private def box23791_6_gram9_run32 : Option (Grid 12) := box23791_6_gram9_run32Rows.map Grid.ofRows
private theorem box23791_6_gram9_run32_eq : (box23791_6_gram9_run0.bind (run row23791Orientation.signs 1 0x2170)) = box23791_6_gram9_run32 := by decide +kernel

private theorem box23791_6_gram9_run : box23791_6_gram8_left.bind (run row23791Orientation.signs 33 0x2170716021607620761071b4b184b182605284328132847187618261502174607160216076206410b287605287328132876182613251502121607320712061204210) = box23791_6_gram9_run32 :=
  run_from_eq row23791Orientation.signs 32 1 0x2170716021607620761071b4b184b182605284328132847187618261502174607160216076206410b287605287328132876182613251502121607320712061204210 box23791_6_gram9_run0_eq (box23791_6_gram9_run32_eq)

def box23791_6_gram9 : Tree 12 := .close 33 0x2170716021607620761071b4b184b182605284328132847187618261502174607160216076206410b287605287328132876182613251502121607320712061204210
private theorem box23791_6_gram9_checked : box23791_6_gram9.checkToFrom row23791Orientation.signs (fun _ => false) box23791_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box23791_6_gram9_run (by decide +kernel)

private def box23791_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_6_gram8_right.bind (run row23791Orientation.signs 28 0xb382648154818261923191628532813282616410b2879186a893928398636352615260527532813282619231872153215021732071203210))).map Grid.toRows)
private def box23791_6_gram10_run0 : Option (Grid 12) := box23791_6_gram10_run0Rows.map Grid.ofRows
private theorem box23791_6_gram10_run0_eq : (box23791_6_gram8_right.bind (run row23791Orientation.signs 28 0xb382648154818261923191628532813282616410b2879186a893928398636352615260527532813282619231872153215021732071203210)) = box23791_6_gram10_run0 := by decide +kernel

private theorem box23791_6_gram10_run : box23791_6_gram8_right.bind (run row23791Orientation.signs 28 0xb382648154818261923191628532813282616410b2879186a893928398636352615260527532813282619231872153215021732071203210) = box23791_6_gram10_run0 :=
  box23791_6_gram10_run0_eq

private def box23791_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_6_gram10_run0 0 0 0 7 (108760054156631) false).map Grid.toRows)
private def box23791_6_gram10_left : Option (Grid 12) := box23791_6_gram10_leftRows.map Grid.ofRows
private theorem box23791_6_gram10_left_eq : splitChild? row23791Orientation.signs box23791_6_gram10_run0 0 0 0 7 (108760054156631) false = box23791_6_gram10_left := by decide +kernel

private def box23791_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_6_gram10_run0 0 0 0 7 (108760054156631) true).map Grid.toRows)
private def box23791_6_gram10_right : Option (Grid 12) := box23791_6_gram10_rightRows.map Grid.ofRows
private theorem box23791_6_gram10_right_eq : splitChild? row23791Orientation.signs box23791_6_gram10_run0 0 0 0 7 (108760054156631) true = box23791_6_gram10_right := by decide +kernel

private def box23791_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_6_gram10_left.bind (run row23791Orientation.signs 32 0x71b4b164b182b681b6716471b2717621642171a4b16474324251543164214321a17671b4b1644273b182a182b681437142516421432154704260a8b7a697a297b287b18497628432438184716471876174514251647054707460762073207120))).map Grid.toRows)
private def box23791_6_gram11_run0 : Option (Grid 12) := box23791_6_gram11_run0Rows.map Grid.ofRows
private theorem box23791_6_gram11_run0_eq : (box23791_6_gram10_left.bind (run row23791Orientation.signs 32 0x71b4b164b182b681b6716471b2717621642171a4b16474324251543164214321a17671b4b1644273b182a182b681437142516421432154704260a8b7a697a297b287b18497628432438184716471876174514251647054707460762073207120)) = box23791_6_gram11_run0 := by decide +kernel

private def box23791_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_6_gram11_run0.bind (run row23791Orientation.signs 16 0x71b4b164b182b681b6716471b2717621642171a4b16474324251543164214321))).map Grid.toRows)
private def box23791_6_gram11_run32 : Option (Grid 12) := box23791_6_gram11_run32Rows.map Grid.ofRows
private theorem box23791_6_gram11_run32_eq : (box23791_6_gram11_run0.bind (run row23791Orientation.signs 16 0x71b4b164b182b681b6716471b2717621642171a4b16474324251543164214321)) = box23791_6_gram11_run32 := by decide +kernel

private theorem box23791_6_gram11_run : box23791_6_gram10_left.bind (run row23791Orientation.signs 48 0x71b4b164b182b681b6716471b2717621642171a4b16474324251543164214321a17671b4b1644273b182a182b681437142516421432154704260a8b7a697a297b287b18497628432438184716471876174514251647054707460762073207120) = box23791_6_gram11_run32 :=
  run_from_eq row23791Orientation.signs 32 16 0x71b4b164b182b681b6716471b2717621642171a4b16474324251543164214321a17671b4b1644273b182a182b681437142516421432154704260a8b7a697a297b287b18497628432438184716471876174514251647054707460762073207120 box23791_6_gram11_run0_eq (box23791_6_gram11_run32_eq)

def box23791_6_gram11 : Tree 12 := .close 48 0x71b4b164b182b681b6716471b2717621642171a4b16474324251543164214321a17671b4b1644273b182a182b681437142516421432154704260a8b7a697a297b287b18497628432438184716471876174514251647054707460762073207120
private theorem box23791_6_gram11_checked : box23791_6_gram11.checkToFrom row23791Orientation.signs (fun _ => false) box23791_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box23791_6_gram11_run (by decide +kernel)

private def box23791_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_6_gram10_right.bind (run row23791Orientation.signs 16 0x71b4b184b18284b184717451b184b27387327532548184718721746073207120))).map Grid.toRows)
private def box23791_6_gram12_run0 : Option (Grid 12) := box23791_6_gram12_run0Rows.map Grid.ofRows
private theorem box23791_6_gram12_run0_eq : (box23791_6_gram10_right.bind (run row23791Orientation.signs 16 0x71b4b184b18284b184717451b184b27387327532548184718721746073207120)) = box23791_6_gram12_run0 := by decide +kernel

private theorem box23791_6_gram12_run : box23791_6_gram10_right.bind (run row23791Orientation.signs 16 0x71b4b184b18284b184717451b184b27387327532548184718721746073207120) = box23791_6_gram12_run0 :=
  box23791_6_gram12_run0_eq

def box23791_6_gram12 : Tree 12 := .close 16 0x71b4b184b18284b184717451b184b27387327532548184718721746073207120
private theorem box23791_6_gram12_checked : box23791_6_gram12.checkToFrom row23791Orientation.signs (fun _ => false) box23791_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box23791_6_gram12_run (by decide +kernel)

def box23791_6_gram10 : Tree 12 := .split 28 0xb382648154818261923191628532813282616410b2879186a893928398636352615260527532813282619231872153215021732071203210 0 7 (108760054156631) box23791_6_gram11 box23791_6_gram12
private theorem box23791_6_gram10_checked : box23791_6_gram10.checkToFrom row23791Orientation.signs (fun _ => false) box23791_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box23791_6_gram10_run box23791_6_gram10_left_eq box23791_6_gram10_right_eq box23791_6_gram11_checked box23791_6_gram12_checked

def box23791_6_gram8 : Tree 12 := .split 1 0x7620 1 2 (68622284221904) box23791_6_gram9 box23791_6_gram10
private theorem box23791_6_gram8_checked : box23791_6_gram8.checkToFrom row23791Orientation.signs (fun _ => false) box23791_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box23791_6_gram8_run box23791_6_gram8_left_eq box23791_6_gram8_right_eq box23791_6_gram9_checked box23791_6_gram10_checked

def box23791_6_gram4 : Tree 12 := .split 21 0x928398636352605281328032648182619160321081328261806153215021216060528132502161203210 0 7 (97914071947015) box23791_6_gram5 box23791_6_gram8
private theorem box23791_6_gram4_checked : box23791_6_gram4.checkToFrom row23791Orientation.signs (fun _ => false) box23791_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box23791_6_gram4_run box23791_6_gram4_left_eq box23791_6_gram4_right_eq box23791_6_gram5_checked box23791_6_gram8_checked

private def box23791_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_6_gram3_right.bind (run row23791Orientation.signs 32 0x91867395a89392839863b38276816481826180613210b287718263526152605287327532813280325481826164515321502191602130732071203210739597536152605285328132826121303210615281325021213073203210))).map Grid.toRows)
private def box23791_6_gram13_run0 : Option (Grid 12) := box23791_6_gram13_run0Rows.map Grid.ofRows
private theorem box23791_6_gram13_run0_eq : (box23791_6_gram3_right.bind (run row23791Orientation.signs 32 0x91867395a89392839863b38276816481826180613210b287718263526152605287327532813280325481826164515321502191602130732071203210739597536152605285328132826121303210615281325021213073203210)) = box23791_6_gram13_run0 := by decide +kernel

private def box23791_6_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_6_gram13_run0.bind (run row23791Orientation.signs 13 0x91867395a89392839863b38276816481826180613210b2877182))).map Grid.toRows)
private def box23791_6_gram13_run32 : Option (Grid 12) := box23791_6_gram13_run32Rows.map Grid.ofRows
private theorem box23791_6_gram13_run32_eq : (box23791_6_gram13_run0.bind (run row23791Orientation.signs 13 0x91867395a89392839863b38276816481826180613210b2877182)) = box23791_6_gram13_run32 := by decide +kernel

private theorem box23791_6_gram13_run : box23791_6_gram3_right.bind (run row23791Orientation.signs 45 0x91867395a89392839863b38276816481826180613210b287718263526152605287327532813280325481826164515321502191602130732071203210739597536152605285328132826121303210615281325021213073203210) = box23791_6_gram13_run32 :=
  run_from_eq row23791Orientation.signs 32 13 0x91867395a89392839863b38276816481826180613210b287718263526152605287327532813280325481826164515321502191602130732071203210739597536152605285328132826121303210615281325021213073203210 box23791_6_gram13_run0_eq (box23791_6_gram13_run32_eq)

private def box23791_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_6_gram13_run32 0 0 0 7 (97914071947015) false).map Grid.toRows)
private def box23791_6_gram13_left : Option (Grid 12) := box23791_6_gram13_leftRows.map Grid.ofRows
private theorem box23791_6_gram13_left_eq : splitChild? row23791Orientation.signs box23791_6_gram13_run32 0 0 0 7 (97914071947015) false = box23791_6_gram13_left := by decide +kernel

private def box23791_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_6_gram13_run32 0 0 0 7 (97914071947015) true).map Grid.toRows)
private def box23791_6_gram13_right : Option (Grid 12) := box23791_6_gram13_rightRows.map Grid.ofRows
private theorem box23791_6_gram13_right_eq : splitChild? row23791Orientation.signs box23791_6_gram13_run32 0 0 0 7 (97914071947015) true = box23791_6_gram13_right := by decide +kernel

private def box23791_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_6_gram13_left.bind (run row23791Orientation.signs 32 0x73a5a395a593a391a541731091a7a176a37571a4a56275327432438142614251a54164908470547094a7a697a297a1767395a1827451405154709760a8b7a697a29791627532743243814281425140519231769084705470976074608720762073207120))).map Grid.toRows)
private def box23791_6_gram14_run0 : Option (Grid 12) := box23791_6_gram14_run0Rows.map Grid.ofRows
private theorem box23791_6_gram14_run0_eq : (box23791_6_gram13_left.bind (run row23791Orientation.signs 32 0x73a5a395a593a391a541731091a7a176a37571a4a56275327432438142614251a54164908470547094a7a697a297a1767395a1827451405154709760a8b7a697a29791627532743243814281425140519231769084705470976074608720762073207120)) = box23791_6_gram14_run0 := by decide +kernel

private def box23791_6_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_6_gram14_run0.bind (run row23791Orientation.signs 18 0x73a5a395a593a391a541731091a7a176a37571a4a56275327432438142614251a5416490))).map Grid.toRows)
private def box23791_6_gram14_run32 : Option (Grid 12) := box23791_6_gram14_run32Rows.map Grid.ofRows
private theorem box23791_6_gram14_run32_eq : (box23791_6_gram14_run0.bind (run row23791Orientation.signs 18 0x73a5a395a593a391a541731091a7a176a37571a4a56275327432438142614251a5416490)) = box23791_6_gram14_run32 := by decide +kernel

private theorem box23791_6_gram14_run : box23791_6_gram13_left.bind (run row23791Orientation.signs 50 0x73a5a395a593a391a541731091a7a176a37571a4a56275327432438142614251a54164908470547094a7a697a297a1767395a1827451405154709760a8b7a697a29791627532743243814281425140519231769084705470976074608720762073207120) = box23791_6_gram14_run32 :=
  run_from_eq row23791Orientation.signs 32 18 0x73a5a395a593a391a541731091a7a176a37571a4a56275327432438142614251a54164908470547094a7a697a297a1767395a1827451405154709760a8b7a697a29791627532743243814281425140519231769084705470976074608720762073207120 box23791_6_gram14_run0_eq (box23791_6_gram14_run32_eq)

def box23791_6_gram14 : Tree 12 := .close 50 0x73a5a395a593a391a541731091a7a176a37571a4a56275327432438142614251a54164908470547094a7a697a297a1767395a1827451405154709760a8b7a697a29791627532743243814281425140519231769084705470976074608720762073207120
private theorem box23791_6_gram14_checked : box23791_6_gram14.checkToFrom row23791Orientation.signs (fun _ => false) box23791_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box23791_6_gram14_run (by decide +kernel)

private def box23791_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_6_gram13_right.bind (run row23791Orientation.signs 2 0x64214251))).map Grid.toRows)
private def box23791_6_gram15_run0 : Option (Grid 12) := box23791_6_gram15_run0Rows.map Grid.ofRows
private theorem box23791_6_gram15_run0_eq : (box23791_6_gram13_right.bind (run row23791Orientation.signs 2 0x64214251)) = box23791_6_gram15_run0 := by decide +kernel

private theorem box23791_6_gram15_run : box23791_6_gram13_right.bind (run row23791Orientation.signs 2 0x64214251) = box23791_6_gram15_run0 :=
  box23791_6_gram15_run0_eq

private def box23791_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_6_gram15_run0 0 0 0 7 (108760054156631) false).map Grid.toRows)
private def box23791_6_gram15_left : Option (Grid 12) := box23791_6_gram15_leftRows.map Grid.ofRows
private theorem box23791_6_gram15_left_eq : splitChild? row23791Orientation.signs box23791_6_gram15_run0 0 0 0 7 (108760054156631) false = box23791_6_gram15_left := by decide +kernel

private def box23791_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_6_gram15_run0 0 0 0 7 (108760054156631) true).map Grid.toRows)
private def box23791_6_gram15_right : Option (Grid 12) := box23791_6_gram15_rightRows.map Grid.ofRows
private theorem box23791_6_gram15_right_eq : splitChild? row23791Orientation.signs box23791_6_gram15_run0 0 0 0 7 (108760054156631) true = box23791_6_gram15_right := by decide +kernel

private def box23791_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_6_gram15_left.bind (run row23791Orientation.signs 15 0x4261649094a7745175327432438142818470547097607460762073207120))).map Grid.toRows)
private def box23791_6_gram16_run0 : Option (Grid 12) := box23791_6_gram16_run0Rows.map Grid.ofRows
private theorem box23791_6_gram16_run0_eq : (box23791_6_gram15_left.bind (run row23791Orientation.signs 15 0x4261649094a7745175327432438142818470547097607460762073207120)) = box23791_6_gram16_run0 := by decide +kernel

private theorem box23791_6_gram16_run : box23791_6_gram15_left.bind (run row23791Orientation.signs 15 0x4261649094a7745175327432438142818470547097607460762073207120) = box23791_6_gram16_run0 :=
  box23791_6_gram16_run0_eq

private def box23791_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_6_gram16_run0 0 0 1 2 (91749213906128) false).map Grid.toRows)
private def box23791_6_gram16_left : Option (Grid 12) := box23791_6_gram16_leftRows.map Grid.ofRows
private theorem box23791_6_gram16_left_eq : splitChild? row23791Orientation.signs box23791_6_gram16_run0 0 0 1 2 (91749213906128) false = box23791_6_gram16_left := by decide +kernel

private def box23791_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_6_gram16_run0 0 0 1 2 (91749213906128) true).map Grid.toRows)
private def box23791_6_gram16_right : Option (Grid 12) := box23791_6_gram16_rightRows.map Grid.ofRows
private theorem box23791_6_gram16_right_eq : splitChild? row23791Orientation.signs box23791_6_gram16_run0 0 0 1 2 (91749213906128) true = box23791_6_gram16_right := by decide +kernel

private def box23791_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_6_gram16_left.bind (run row23791Orientation.signs 28 0x91a797a471a4a174a19394539562a342743242519231432194a7a29791869283547342739863975363526152437153214321732071203210))).map Grid.toRows)
private def box23791_6_gram17_run0 : Option (Grid 12) := box23791_6_gram17_run0Rows.map Grid.ofRows
private theorem box23791_6_gram17_run0_eq : (box23791_6_gram16_left.bind (run row23791Orientation.signs 28 0x91a797a471a4a174a19394539562a342743242519231432194a7a29791869283547342739863975363526152437153214321732071203210)) = box23791_6_gram17_run0 := by decide +kernel

private theorem box23791_6_gram17_run : box23791_6_gram16_left.bind (run row23791Orientation.signs 28 0x91a797a471a4a174a19394539562a342743242519231432194a7a29791869283547342739863975363526152437153214321732071203210) = box23791_6_gram17_run0 :=
  box23791_6_gram17_run0_eq

def box23791_6_gram17 : Tree 12 := .close 28 0x91a797a471a4a174a19394539562a342743242519231432194a7a29791869283547342739863975363526152437153214321732071203210
private theorem box23791_6_gram17_checked : box23791_6_gram17.checkToFrom row23791Orientation.signs (fun _ => false) box23791_6_gram16_left = true :=
  Tree.checkToFrom_close_eq box23791_6_gram17_run (by decide +kernel)

private def box23791_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_6_gram16_right.bind (run row23791Orientation.signs 29 0xa174a162743242514321427021307120321074a994a7a697a2979753945375327432543276814371426142517321532143215470213071203210))).map Grid.toRows)
private def box23791_6_gram18_run0 : Option (Grid 12) := box23791_6_gram18_run0Rows.map Grid.ofRows
private theorem box23791_6_gram18_run0_eq : (box23791_6_gram16_right.bind (run row23791Orientation.signs 29 0xa174a162743242514321427021307120321074a994a7a697a2979753945375327432543276814371426142517321532143215470213071203210)) = box23791_6_gram18_run0 := by decide +kernel

private theorem box23791_6_gram18_run : box23791_6_gram16_right.bind (run row23791Orientation.signs 29 0xa174a162743242514321427021307120321074a994a7a697a2979753945375327432543276814371426142517321532143215470213071203210) = box23791_6_gram18_run0 :=
  box23791_6_gram18_run0_eq

def box23791_6_gram18 : Tree 12 := .close 29 0xa174a162743242514321427021307120321074a994a7a697a2979753945375327432543276814371426142517321532143215470213071203210
private theorem box23791_6_gram18_checked : box23791_6_gram18.checkToFrom row23791Orientation.signs (fun _ => false) box23791_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box23791_6_gram18_run (by decide +kernel)

def box23791_6_gram16 : Tree 12 := .split 15 0x4261649094a7745175327432438142818470547097607460762073207120 1 2 (91749213906128) box23791_6_gram17 box23791_6_gram18
private theorem box23791_6_gram16_checked : box23791_6_gram16.checkToFrom row23791Orientation.signs (fun _ => false) box23791_6_gram15_left = true :=
  Tree.checkToFrom_split_eq box23791_6_gram16_run box23791_6_gram16_left_eq box23791_6_gram16_right_eq box23791_6_gram17_checked box23791_6_gram18_checked

private def box23791_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_6_gram15_right.bind (run row23791Orientation.signs 31 0x217071b4b18484b2b18284b14261649094a7b184b273b382b18284328471745142515470b273b38274515470b27397538732753287217460762073207120))).map Grid.toRows)
private def box23791_6_gram19_run0 : Option (Grid 12) := box23791_6_gram19_run0Rows.map Grid.ofRows
private theorem box23791_6_gram19_run0_eq : (box23791_6_gram15_right.bind (run row23791Orientation.signs 31 0x217071b4b18484b2b18284b14261649094a7b184b273b382b18284328471745142515470b273b38274515470b27397538732753287217460762073207120)) = box23791_6_gram19_run0 := by decide +kernel

private theorem box23791_6_gram19_run : box23791_6_gram15_right.bind (run row23791Orientation.signs 31 0x217071b4b18484b2b18284b14261649094a7b184b273b382b18284328471745142515470b273b38274515470b27397538732753287217460762073207120) = box23791_6_gram19_run0 :=
  box23791_6_gram19_run0_eq

def box23791_6_gram19 : Tree 12 := .close 31 0x217071b4b18484b2b18284b14261649094a7b184b273b382b18284328471745142515470b273b38274515470b27397538732753287217460762073207120
private theorem box23791_6_gram19_checked : box23791_6_gram19.checkToFrom row23791Orientation.signs (fun _ => false) box23791_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box23791_6_gram19_run (by decide +kernel)

def box23791_6_gram15 : Tree 12 := .split 2 0x64214251 0 7 (108760054156631) box23791_6_gram16 box23791_6_gram19
private theorem box23791_6_gram15_checked : box23791_6_gram15.checkToFrom row23791Orientation.signs (fun _ => false) box23791_6_gram13_right = true :=
  Tree.checkToFrom_split_eq box23791_6_gram15_run box23791_6_gram15_left_eq box23791_6_gram15_right_eq box23791_6_gram16_checked box23791_6_gram19_checked

def box23791_6_gram13 : Tree 12 := .split 45 0x91867395a89392839863b38276816481826180613210b287718263526152605287327532813280325481826164515321502191602130732071203210739597536152605285328132826121303210615281325021213073203210 0 7 (97914071947015) box23791_6_gram14 box23791_6_gram15
private theorem box23791_6_gram13_checked : box23791_6_gram13.checkToFrom row23791Orientation.signs (fun _ => false) box23791_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box23791_6_gram13_run box23791_6_gram13_left_eq box23791_6_gram13_right_eq box23791_6_gram14_checked box23791_6_gram15_checked

def box23791_6_gram3 : Tree 12 := .split 0 0x0 1 2 (82171175363008) box23791_6_gram4 box23791_6_gram13
private theorem box23791_6_gram3_checked : box23791_6_gram3.checkToFrom row23791Orientation.signs (fun _ => false) box23791_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box23791_6_gram3_run box23791_6_gram3_left_eq box23791_6_gram3_right_eq box23791_6_gram4_checked box23791_6_gram13_checked

def box23791_6_gram1 : Tree 12 := .split 9 0x708280612130321061522130321021303210 0 7 (76222107527782) box23791_6_gram2 box23791_6_gram3
theorem box23791_6_gram1_checked : box23791_6_gram1.checkToFrom row23791Orientation.signs (fun _ => false) box23791_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box23791_6_gram1_run box23791_6_gram1_left_eq box23791_6_gram1_right_eq box23791_6_gram2_checked box23791_6_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
