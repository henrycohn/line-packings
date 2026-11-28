module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box04.Bounds

/-! # Gram checks for row 23791 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23791_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_4_gram0_left.bind (run row23791Orientation.signs 12 0x768171207082806121307395975361527320321021303210))).map Grid.toRows)
private def box23791_4_gram1_run0 : Option (Grid 12) := box23791_4_gram1_run0Rows.map Grid.ofRows
private theorem box23791_4_gram1_run0_eq : (box23791_4_gram0_left.bind (run row23791Orientation.signs 12 0x768171207082806121307395975361527320321021303210)) = box23791_4_gram1_run0 := by decide +kernel

private theorem box23791_4_gram1_run : box23791_4_gram0_left.bind (run row23791Orientation.signs 12 0x768171207082806121307395975361527320321021303210) = box23791_4_gram1_run0 :=
  box23791_4_gram1_run0_eq

private def box23791_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_4_gram1_run0 0 0 0 7 (73833042990917) false).map Grid.toRows)
private def box23791_4_gram1_left : Option (Grid 12) := box23791_4_gram1_leftRows.map Grid.ofRows
private theorem box23791_4_gram1_left_eq : splitChild? row23791Orientation.signs box23791_4_gram1_run0 0 0 0 7 (73833042990917) false = box23791_4_gram1_left := by decide +kernel

private def box23791_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_4_gram1_run0 0 0 0 7 (73833042990917) true).map Grid.toRows)
private def box23791_4_gram1_right : Option (Grid 12) := box23791_4_gram1_rightRows.map Grid.ofRows
private theorem box23791_4_gram1_right_eq : splitChild? row23791Orientation.signs box23791_4_gram1_run0 0 0 0 7 (73833042990917) true = box23791_4_gram1_right := by decide +kernel

private def box23791_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_4_gram1_left.bind (run row23791Orientation.signs 32 0x71a474515470a16071606150a1407430a697a076507673957453a072607275627062438176908470547097607620a6975073807260727681876197609750713076207320))).map Grid.toRows)
private def box23791_4_gram2_run0 : Option (Grid 12) := box23791_4_gram2_run0Rows.map Grid.ofRows
private theorem box23791_4_gram2_run0_eq : (box23791_4_gram1_left.bind (run row23791Orientation.signs 32 0x71a474515470a16071606150a1407430a697a076507673957453a072607275627062438176908470547097607620a6975073807260727681876197609750713076207320)) = box23791_4_gram2_run0 := by decide +kernel

private def box23791_4_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_4_gram2_run0.bind (run row23791Orientation.signs 2 0x71a47451))).map Grid.toRows)
private def box23791_4_gram2_run32 : Option (Grid 12) := box23791_4_gram2_run32Rows.map Grid.ofRows
private theorem box23791_4_gram2_run32_eq : (box23791_4_gram2_run0.bind (run row23791Orientation.signs 2 0x71a47451)) = box23791_4_gram2_run32 := by decide +kernel

private theorem box23791_4_gram2_run : box23791_4_gram1_left.bind (run row23791Orientation.signs 34 0x71a474515470a16071606150a1407430a697a076507673957453a072607275627062438176908470547097607620a6975073807260727681876197609750713076207320) = box23791_4_gram2_run32 :=
  run_from_eq row23791Orientation.signs 32 2 0x71a474515470a16071606150a1407430a697a076507673957453a072607275627062438176908470547097607620a6975073807260727681876197609750713076207320 box23791_4_gram2_run0_eq (box23791_4_gram2_run32_eq)

def box23791_4_gram2 : Tree 12 := .close 34 0x71a474515470a16071606150a1407430a697a076507673957453a072607275627062438176908470547097607620a6975073807260727681876197609750713076207320
private theorem box23791_4_gram2_checked : box23791_4_gram2.checkToFrom row23791Orientation.signs (fun _ => false) box23791_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box23791_4_gram2_run (by decide +kernel)

private theorem box23791_4_gram3_run : box23791_4_gram1_right.bind (run row23791Orientation.signs 0 0x0) = box23791_4_gram1_right :=
  run_from_zero row23791Orientation.signs 0 box23791_4_gram1_right

private def box23791_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_4_gram1_right 0 0 1 2 (80579323770462) false).map Grid.toRows)
private def box23791_4_gram3_left : Option (Grid 12) := box23791_4_gram3_leftRows.map Grid.ofRows
private theorem box23791_4_gram3_left_eq : splitChild? row23791Orientation.signs box23791_4_gram1_right 0 0 1 2 (80579323770462) false = box23791_4_gram3_left := by decide +kernel

private def box23791_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_4_gram1_right 0 0 1 2 (80579323770462) true).map Grid.toRows)
private def box23791_4_gram3_right : Option (Grid 12) := box23791_4_gram3_rightRows.map Grid.ofRows
private theorem box23791_4_gram3_right_eq : splitChild? row23791Orientation.signs box23791_4_gram1_right 0 0 1 2 (80579323770462) true = box23791_4_gram3_right := by decide +kernel

private def box23791_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_4_gram3_left.bind (run row23791Orientation.signs 32 0x9186928398639162635260526432813282618061923153215021321092839863635261528132648182612160631032106152605281328261502191602160605281325021612042103210))).map Grid.toRows)
private def box23791_4_gram4_run0 : Option (Grid 12) := box23791_4_gram4_run0Rows.map Grid.ofRows
private theorem box23791_4_gram4_run0_eq : (box23791_4_gram3_left.bind (run row23791Orientation.signs 32 0x9186928398639162635260526432813282618061923153215021321092839863635261528132648182612160631032106152605281328261502191602160605281325021612042103210)) = box23791_4_gram4_run0 := by decide +kernel

private def box23791_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_4_gram4_run0.bind (run row23791Orientation.signs 5 0x91869283986391626352))).map Grid.toRows)
private def box23791_4_gram4_run32 : Option (Grid 12) := box23791_4_gram4_run32Rows.map Grid.ofRows
private theorem box23791_4_gram4_run32_eq : (box23791_4_gram4_run0.bind (run row23791Orientation.signs 5 0x91869283986391626352)) = box23791_4_gram4_run32 := by decide +kernel

private theorem box23791_4_gram4_run : box23791_4_gram3_left.bind (run row23791Orientation.signs 37 0x9186928398639162635260526432813282618061923153215021321092839863635261528132648182612160631032106152605281328261502191602160605281325021612042103210) = box23791_4_gram4_run32 :=
  run_from_eq row23791Orientation.signs 32 5 0x9186928398639162635260526432813282618061923153215021321092839863635261528132648182612160631032106152605281328261502191602160605281325021612042103210 box23791_4_gram4_run0_eq (box23791_4_gram4_run32_eq)

private def box23791_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_4_gram4_run32 0 0 0 7 (95800041193185) false).map Grid.toRows)
private def box23791_4_gram4_left : Option (Grid 12) := box23791_4_gram4_leftRows.map Grid.ofRows
private theorem box23791_4_gram4_left_eq : splitChild? row23791Orientation.signs box23791_4_gram4_run32 0 0 0 7 (95800041193185) false = box23791_4_gram4_left := by decide +kernel

private def box23791_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_4_gram4_run32 0 0 0 7 (95800041193185) true).map Grid.toRows)
private def box23791_4_gram4_right : Option (Grid 12) := box23791_4_gram4_rightRows.map Grid.ofRows
private theorem box23791_4_gram4_right_eq : splitChild? row23791Orientation.signs box23791_4_gram4_run32 0 0 0 7 (95800041193185) true = box23791_4_gram4_right := by decide +kernel

private def box23791_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_4_gram4_left.bind (run row23791Orientation.signs 32 0xa693a67363726352a391a6713271762173217130731091a7a176a37571a4a6937451a5417621a176a37571a4a5415470a5407430a176739571a4a18275325470a8607430a896a0767395753243214260a697a2977395a072753243818470647097607460a2977395876176909760762073207120))).map Grid.toRows)
private def box23791_4_gram5_run0 : Option (Grid 12) := box23791_4_gram5_run0Rows.map Grid.ofRows
private theorem box23791_4_gram5_run0_eq : (box23791_4_gram4_left.bind (run row23791Orientation.signs 32 0xa693a67363726352a391a6713271762173217130731091a7a176a37571a4a6937451a5417621a176a37571a4a5415470a5407430a176739571a4a18275325470a8607430a896a0767395753243214260a697a2977395a072753243818470647097607460a2977395876176909760762073207120)) = box23791_4_gram5_run0 := by decide +kernel

private def box23791_4_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_4_gram5_run0.bind (run row23791Orientation.signs 26 0xa693a67363726352a391a6713271762173217130731091a7a176a37571a4a6937451a5417621a176a37571a4a5415470a5407430))).map Grid.toRows)
private def box23791_4_gram5_run32 : Option (Grid 12) := box23791_4_gram5_run32Rows.map Grid.ofRows
private theorem box23791_4_gram5_run32_eq : (box23791_4_gram5_run0.bind (run row23791Orientation.signs 26 0xa693a67363726352a391a6713271762173217130731091a7a176a37571a4a6937451a5417621a176a37571a4a5415470a5407430)) = box23791_4_gram5_run32 := by decide +kernel

private theorem box23791_4_gram5_run : box23791_4_gram4_left.bind (run row23791Orientation.signs 58 0xa693a67363726352a391a6713271762173217130731091a7a176a37571a4a6937451a5417621a176a37571a4a5415470a5407430a176739571a4a18275325470a8607430a896a0767395753243214260a697a2977395a072753243818470647097607460a2977395876176909760762073207120) = box23791_4_gram5_run32 :=
  run_from_eq row23791Orientation.signs 32 26 0xa693a67363726352a391a6713271762173217130731091a7a176a37571a4a6937451a5417621a176a37571a4a5415470a5407430a176739571a4a18275325470a8607430a896a0767395753243214260a697a2977395a072753243818470647097607460a2977395876176909760762073207120 box23791_4_gram5_run0_eq (box23791_4_gram5_run32_eq)

def box23791_4_gram5 : Tree 12 := .close 58 0xa693a67363726352a391a6713271762173217130731091a7a176a37571a4a6937451a5417621a176a37571a4a5415470a5407430a176739571a4a18275325470a8607430a896a0767395753243214260a697a2977395a072753243818470647097607460a2977395876176909760762073207120
private theorem box23791_4_gram5_checked : box23791_4_gram5.checkToFrom row23791Orientation.signs (fun _ => false) box23791_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box23791_4_gram5_run (by decide +kernel)

private def box23791_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_4_gram4_right.bind (run row23791Orientation.signs 5 0xb2878761746071607620))).map Grid.toRows)
private def box23791_4_gram6_run0 : Option (Grid 12) := box23791_4_gram6_run0Rows.map Grid.ofRows
private theorem box23791_4_gram6_run0_eq : (box23791_4_gram4_right.bind (run row23791Orientation.signs 5 0xb2878761746071607620)) = box23791_4_gram6_run0 := by decide +kernel

private theorem box23791_4_gram6_run : box23791_4_gram4_right.bind (run row23791Orientation.signs 5 0xb2878761746071607620) = box23791_4_gram6_run0 :=
  box23791_4_gram6_run0_eq

private def box23791_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_4_gram6_run0 0 0 1 2 (66828598277819) false).map Grid.toRows)
private def box23791_4_gram6_left : Option (Grid 12) := box23791_4_gram6_leftRows.map Grid.ofRows
private theorem box23791_4_gram6_left_eq : splitChild? row23791Orientation.signs box23791_4_gram6_run0 0 0 1 2 (66828598277819) false = box23791_4_gram6_left := by decide +kernel

private def box23791_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_4_gram6_run0 0 0 1 2 (66828598277819) true).map Grid.toRows)
private def box23791_4_gram6_right : Option (Grid 12) := box23791_4_gram6_rightRows.map Grid.ofRows
private theorem box23791_4_gram6_right_eq : splitChild? row23791Orientation.signs box23791_4_gram6_run0 0 0 1 2 (66828598277819) true = box23791_4_gram6_right := by decide +kernel

private def box23791_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_4_gram6_left.bind (run row23791Orientation.signs 22 0xb283b273b382b372b281b27182617321716021607620732071b4b184b1828432813282613251602161204210))).map Grid.toRows)
private def box23791_4_gram7_run0 : Option (Grid 12) := box23791_4_gram7_run0Rows.map Grid.ofRows
private theorem box23791_4_gram7_run0_eq : (box23791_4_gram6_left.bind (run row23791Orientation.signs 22 0xb283b273b382b372b281b27182617321716021607620732071b4b184b1828432813282613251602161204210)) = box23791_4_gram7_run0 := by decide +kernel

private theorem box23791_4_gram7_run : box23791_4_gram6_left.bind (run row23791Orientation.signs 22 0xb283b273b382b372b281b27182617321716021607620732071b4b184b1828432813282613251602161204210) = box23791_4_gram7_run0 :=
  box23791_4_gram7_run0_eq

def box23791_4_gram7 : Tree 12 := .close 22 0xb283b273b382b372b281b27182617321716021607620732071b4b184b1828432813282613251602161204210
private theorem box23791_4_gram7_checked : box23791_4_gram7.checkToFrom row23791Orientation.signs (fun _ => false) box23791_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box23791_4_gram7_run (by decide +kernel)

private def box23791_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_4_gram6_right.bind (run row23791Orientation.signs 32 0x42b3b273427343b2b3824371b2717451425173214321547042b771b4b184b18284b154814381b28184718261746071b4b184b273b382b1828432813282616421746076206410b28773959753615260528532753281328261872153215021732071203210))).map Grid.toRows)
private def box23791_4_gram8_run0 : Option (Grid 12) := box23791_4_gram8_run0Rows.map Grid.ofRows
private theorem box23791_4_gram8_run0_eq : (box23791_4_gram6_right.bind (run row23791Orientation.signs 32 0x42b3b273427343b2b3824371b2717451425173214321547042b771b4b184b18284b154814381b28184718261746071b4b184b273b382b1828432813282616421746076206410b28773959753615260528532753281328261872153215021732071203210)) = box23791_4_gram8_run0 := by decide +kernel

private def box23791_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_4_gram8_run0.bind (run row23791Orientation.signs 18 0x42b3b273427343b2b3824371b2717451425173214321547042b771b4b184b18284b15481))).map Grid.toRows)
private def box23791_4_gram8_run32 : Option (Grid 12) := box23791_4_gram8_run32Rows.map Grid.ofRows
private theorem box23791_4_gram8_run32_eq : (box23791_4_gram8_run0.bind (run row23791Orientation.signs 18 0x42b3b273427343b2b3824371b2717451425173214321547042b771b4b184b18284b15481)) = box23791_4_gram8_run32 := by decide +kernel

private theorem box23791_4_gram8_run : box23791_4_gram6_right.bind (run row23791Orientation.signs 50 0x42b3b273427343b2b3824371b2717451425173214321547042b771b4b184b18284b154814381b28184718261746071b4b184b273b382b1828432813282616421746076206410b28773959753615260528532753281328261872153215021732071203210) = box23791_4_gram8_run32 :=
  run_from_eq row23791Orientation.signs 32 18 0x42b3b273427343b2b3824371b2717451425173214321547042b771b4b184b18284b154814381b28184718261746071b4b184b273b382b1828432813282616421746076206410b28773959753615260528532753281328261872153215021732071203210 box23791_4_gram8_run0_eq (box23791_4_gram8_run32_eq)

def box23791_4_gram8 : Tree 12 := .close 50 0x42b3b273427343b2b3824371b2717451425173214321547042b771b4b184b18284b154814381b28184718261746071b4b184b273b382b1828432813282616421746076206410b28773959753615260528532753281328261872153215021732071203210
private theorem box23791_4_gram8_checked : box23791_4_gram8.checkToFrom row23791Orientation.signs (fun _ => false) box23791_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box23791_4_gram8_run (by decide +kernel)

def box23791_4_gram6 : Tree 12 := .split 5 0xb2878761746071607620 1 2 (66828598277819) box23791_4_gram7 box23791_4_gram8
private theorem box23791_4_gram6_checked : box23791_4_gram6.checkToFrom row23791Orientation.signs (fun _ => false) box23791_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box23791_4_gram6_run box23791_4_gram6_left_eq box23791_4_gram6_right_eq box23791_4_gram7_checked box23791_4_gram8_checked

def box23791_4_gram4 : Tree 12 := .split 37 0x9186928398639162635260526432813282618061923153215021321092839863635261528132648182612160631032106152605281328261502191602160605281325021612042103210 0 7 (95800041193185) box23791_4_gram5 box23791_4_gram6
private theorem box23791_4_gram4_checked : box23791_4_gram4.checkToFrom row23791Orientation.signs (fun _ => false) box23791_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box23791_4_gram4_run box23791_4_gram4_left_eq box23791_4_gram4_right_eq box23791_4_gram5_checked box23791_4_gram6_checked

private def box23791_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_4_gram3_right.bind (run row23791Orientation.signs 32 0x321092839863b3829162635261526052873285327532843281327681648185618261806142519231532150212130732071203210b28791867395a893986387327532813282615321872071826352615281328032548182618061213032107395975361526052753281328261502121307320321073956152853275328132213073203210))).map Grid.toRows)
private def box23791_4_gram9_run0 : Option (Grid 12) := box23791_4_gram9_run0Rows.map Grid.ofRows
private theorem box23791_4_gram9_run0_eq : (box23791_4_gram3_right.bind (run row23791Orientation.signs 32 0x321092839863b3829162635261526052873285327532843281327681648185618261806142519231532150212130732071203210b28791867395a893986387327532813282615321872071826352615281328032548182618061213032107395975361526052753281328261502121307320321073956152853275328132213073203210)) = box23791_4_gram9_run0 := by decide +kernel

private def box23791_4_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_4_gram9_run0.bind (run row23791Orientation.signs 32 0x321092839863b3829162635261526052873285327532843281327681648185618261806142519231532150212130732071203210b28791867395a8939863873275328132))).map Grid.toRows)
private def box23791_4_gram9_run32 : Option (Grid 12) := box23791_4_gram9_run32Rows.map Grid.ofRows
private theorem box23791_4_gram9_run32_eq : (box23791_4_gram9_run0.bind (run row23791Orientation.signs 32 0x321092839863b3829162635261526052873285327532843281327681648185618261806142519231532150212130732071203210b28791867395a8939863873275328132)) = box23791_4_gram9_run32 := by decide +kernel

private def box23791_4_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_4_gram9_run32.bind (run row23791Orientation.signs 2 0x32109283))).map Grid.toRows)
private def box23791_4_gram9_run64 : Option (Grid 12) := box23791_4_gram9_run64Rows.map Grid.ofRows
private theorem box23791_4_gram9_run64_eq : (box23791_4_gram9_run32.bind (run row23791Orientation.signs 2 0x32109283)) = box23791_4_gram9_run64 := by decide +kernel

private theorem box23791_4_gram9_run : box23791_4_gram3_right.bind (run row23791Orientation.signs 66 0x321092839863b3829162635261526052873285327532843281327681648185618261806142519231532150212130732071203210b28791867395a893986387327532813282615321872071826352615281328032548182618061213032107395975361526052753281328261502121307320321073956152853275328132213073203210) = box23791_4_gram9_run64 :=
  run_from_eq row23791Orientation.signs 32 34 0x321092839863b3829162635261526052873285327532843281327681648185618261806142519231532150212130732071203210b28791867395a893986387327532813282615321872071826352615281328032548182618061213032107395975361526052753281328261502121307320321073956152853275328132213073203210 box23791_4_gram9_run0_eq (run_from_eq row23791Orientation.signs 32 2 0x321092839863b3829162635261526052873285327532843281327681648185618261806142519231532150212130732071203210b28791867395a8939863873275328132 box23791_4_gram9_run32_eq (box23791_4_gram9_run64_eq))

private def box23791_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_4_gram9_run64 0 0 0 7 (95800041193185) false).map Grid.toRows)
private def box23791_4_gram9_left : Option (Grid 12) := box23791_4_gram9_leftRows.map Grid.ofRows
private theorem box23791_4_gram9_left_eq : splitChild? row23791Orientation.signs box23791_4_gram9_run64 0 0 0 7 (95800041193185) false = box23791_4_gram9_left := by decide +kernel

private def box23791_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_4_gram9_run64 0 0 0 7 (95800041193185) true).map Grid.toRows)
private def box23791_4_gram9_right : Option (Grid 12) := box23791_4_gram9_rightRows.map Grid.ofRows
private theorem box23791_4_gram9_right_eq : splitChild? row23791Orientation.signs box23791_4_gram9_run64 0 0 0 7 (95800041193185) true = box23791_4_gram9_right := by decide +kernel

private def box23791_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_4_gram9_left.bind (run row23791Orientation.signs 32 0x731071a991a79186a17671a49863a18274324381426142516490847054709760716076206310a8b794a7a697a29773959753607275327451405176907480547097608720762073207120))).map Grid.toRows)
private def box23791_4_gram10_run0 : Option (Grid 12) := box23791_4_gram10_run0Rows.map Grid.ofRows
private theorem box23791_4_gram10_run0_eq : (box23791_4_gram9_left.bind (run row23791Orientation.signs 32 0x731071a991a79186a17671a49863a18274324381426142516490847054709760716076206310a8b794a7a697a29773959753607275327451405176907480547097608720762073207120)) = box23791_4_gram10_run0 := by decide +kernel

private def box23791_4_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_4_gram10_run0.bind (run row23791Orientation.signs 5 0x731071a991a79186a176))).map Grid.toRows)
private def box23791_4_gram10_run32 : Option (Grid 12) := box23791_4_gram10_run32Rows.map Grid.ofRows
private theorem box23791_4_gram10_run32_eq : (box23791_4_gram10_run0.bind (run row23791Orientation.signs 5 0x731071a991a79186a176)) = box23791_4_gram10_run32 := by decide +kernel

private theorem box23791_4_gram10_run : box23791_4_gram9_left.bind (run row23791Orientation.signs 37 0x731071a991a79186a17671a49863a18274324381426142516490847054709760716076206310a8b794a7a697a29773959753607275327451405176907480547097608720762073207120) = box23791_4_gram10_run32 :=
  run_from_eq row23791Orientation.signs 32 5 0x731071a991a79186a17671a49863a18274324381426142516490847054709760716076206310a8b794a7a697a29773959753607275327451405176907480547097608720762073207120 box23791_4_gram10_run0_eq (box23791_4_gram10_run32_eq)

def box23791_4_gram10 : Tree 12 := .close 37 0x731071a991a79186a17671a49863a18274324381426142516490847054709760716076206310a8b794a7a697a29773959753607275327451405176907480547097608720762073207120
private theorem box23791_4_gram10_checked : box23791_4_gram10.checkToFrom row23791Orientation.signs (fun _ => false) box23791_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box23791_4_gram10_run (by decide +kernel)

private def box23791_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_4_gram9_right.bind (run row23791Orientation.signs 3 0x642142515470))).map Grid.toRows)
private def box23791_4_gram11_run0 : Option (Grid 12) := box23791_4_gram11_run0Rows.map Grid.ofRows
private theorem box23791_4_gram11_run0_eq : (box23791_4_gram9_right.bind (run row23791Orientation.signs 3 0x642142515470)) = box23791_4_gram11_run0 := by decide +kernel

private theorem box23791_4_gram11_run : box23791_4_gram9_right.bind (run row23791Orientation.signs 3 0x642142515470) = box23791_4_gram11_run0 :=
  box23791_4_gram11_run0_eq

private def box23791_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_4_gram11_run0 0 0 0 7 (106783540294319) false).map Grid.toRows)
private def box23791_4_gram11_left : Option (Grid 12) := box23791_4_gram11_leftRows.map Grid.ofRows
private theorem box23791_4_gram11_left_eq : splitChild? row23791Orientation.signs box23791_4_gram11_run0 0 0 0 7 (106783540294319) false = box23791_4_gram11_left := by decide +kernel

private def box23791_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_4_gram11_run0 0 0 0 7 (106783540294319) true).map Grid.toRows)
private def box23791_4_gram11_right : Option (Grid 12) := box23791_4_gram11_rightRows.map Grid.ofRows
private theorem box23791_4_gram11_right_eq : splitChild? row23791Orientation.signs box23791_4_gram11_run0 0 0 0 7 (106783540294319) true = box23791_4_gram11_right := by decide +kernel

private def box23791_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_4_gram11_left.bind (run row23791Orientation.signs 32 0x80979087709697a5987597a4a5939753a5827382a87287b176b1b6817451a841a541a241946042b794a7a176a37571a4b164975373827532743287b16481b281a5416490946094a7a176b1647382a18284327432543287b184b1648143214270a8b742b7b16487b184b1b681b281649094a7b1647432b6814371426164214321649094a7a697a2977395b1648732b6814261745142514051642164905470976094a77395b18497537532843284717451425140517690547097607460762073207120))).map Grid.toRows)
private def box23791_4_gram12_run0 : Option (Grid 12) := box23791_4_gram12_run0Rows.map Grid.ofRows
private theorem box23791_4_gram12_run0_eq : (box23791_4_gram11_left.bind (run row23791Orientation.signs 32 0x80979087709697a5987597a4a5939753a5827382a87287b176b1b6817451a841a541a241946042b794a7a176a37571a4b164975373827532743287b16481b281a5416490946094a7a176b1647382a18284327432543287b184b1648143214270a8b742b7b16487b184b1b681b281649094a7b1647432b6814371426164214321649094a7a697a2977395b1648732b6814261745142514051642164905470976094a77395b18497537532843284717451425140517690547097607460762073207120)) = box23791_4_gram12_run0 := by decide +kernel

private def box23791_4_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_4_gram12_run0.bind (run row23791Orientation.signs 32 0x80979087709697a5987597a4a5939753a5827382a87287b176b1b6817451a841a541a241946042b794a7a176a37571a4b164975373827532743287b16481b281a5416490946094a7a176b1647382a18284327432543287b184b1648143214270a8b742b7b16487b184b1b681b281649094a7b1647432b68143714261642143216490))).map Grid.toRows)
private def box23791_4_gram12_run32 : Option (Grid 12) := box23791_4_gram12_run32Rows.map Grid.ofRows
private theorem box23791_4_gram12_run32_eq : (box23791_4_gram12_run0.bind (run row23791Orientation.signs 32 0x80979087709697a5987597a4a5939753a5827382a87287b176b1b6817451a841a541a241946042b794a7a176a37571a4b164975373827532743287b16481b281a5416490946094a7a176b1647382a18284327432543287b184b1648143214270a8b742b7b16487b184b1b681b281649094a7b1647432b68143714261642143216490)) = box23791_4_gram12_run32 := by decide +kernel

private def box23791_4_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_4_gram12_run32.bind (run row23791Orientation.signs 32 0x80979087709697a5987597a4a5939753a5827382a87287b176b1b6817451a841a541a241946042b794a7a176a37571a4b164975373827532743287b16481b281a541))).map Grid.toRows)
private def box23791_4_gram12_run64 : Option (Grid 12) := box23791_4_gram12_run64Rows.map Grid.ofRows
private theorem box23791_4_gram12_run64_eq : (box23791_4_gram12_run32.bind (run row23791Orientation.signs 32 0x80979087709697a5987597a4a5939753a5827382a87287b176b1b6817451a841a541a241946042b794a7a176a37571a4b164975373827532743287b16481b281a541)) = box23791_4_gram12_run64 := by decide +kernel

private def box23791_4_gram12_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_4_gram12_run64.bind (run row23791Orientation.signs 1 0x8097))).map Grid.toRows)
private def box23791_4_gram12_run96 : Option (Grid 12) := box23791_4_gram12_run96Rows.map Grid.ofRows
private theorem box23791_4_gram12_run96_eq : (box23791_4_gram12_run64.bind (run row23791Orientation.signs 1 0x8097)) = box23791_4_gram12_run96 := by decide +kernel

private theorem box23791_4_gram12_run : box23791_4_gram11_left.bind (run row23791Orientation.signs 97 0x80979087709697a5987597a4a5939753a5827382a87287b176b1b6817451a841a541a241946042b794a7a176a37571a4b164975373827532743287b16481b281a5416490946094a7a176b1647382a18284327432543287b184b1648143214270a8b742b7b16487b184b1b681b281649094a7b1647432b6814371426164214321649094a7a697a2977395b1648732b6814261745142514051642164905470976094a77395b18497537532843284717451425140517690547097607460762073207120) = box23791_4_gram12_run96 :=
  run_from_eq row23791Orientation.signs 32 65 0x80979087709697a5987597a4a5939753a5827382a87287b176b1b6817451a841a541a241946042b794a7a176a37571a4b164975373827532743287b16481b281a5416490946094a7a176b1647382a18284327432543287b184b1648143214270a8b742b7b16487b184b1b681b281649094a7b1647432b6814371426164214321649094a7a697a2977395b1648732b6814261745142514051642164905470976094a77395b18497537532843284717451425140517690547097607460762073207120 box23791_4_gram12_run0_eq (run_from_eq row23791Orientation.signs 32 33 0x80979087709697a5987597a4a5939753a5827382a87287b176b1b6817451a841a541a241946042b794a7a176a37571a4b164975373827532743287b16481b281a5416490946094a7a176b1647382a18284327432543287b184b1648143214270a8b742b7b16487b184b1b681b281649094a7b1647432b68143714261642143216490 box23791_4_gram12_run32_eq (run_from_eq row23791Orientation.signs 32 1 0x80979087709697a5987597a4a5939753a5827382a87287b176b1b6817451a841a541a241946042b794a7a176a37571a4b164975373827532743287b16481b281a541 box23791_4_gram12_run64_eq (box23791_4_gram12_run96_eq)))

def box23791_4_gram12 : Tree 12 := .close 97 0x80979087709697a5987597a4a5939753a5827382a87287b176b1b6817451a841a541a241946042b794a7a176a37571a4b164975373827532743287b16481b281a5416490946094a7a176b1647382a18284327432543287b184b1648143214270a8b742b7b16487b184b1b681b281649094a7b1647432b6814371426164214321649094a7a697a2977395b1648732b6814261745142514051642164905470976094a77395b18497537532843284717451425140517690547097607460762073207120
private theorem box23791_4_gram12_checked : box23791_4_gram12.checkToFrom row23791Orientation.signs (fun _ => false) box23791_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box23791_4_gram12_run (by decide +kernel)

private def box23791_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_4_gram11_right.bind (run row23791Orientation.signs 32 0x817474b384b243b2b3828732437174514321731042b871b4b164b273b382b182b6816421649094a7b184b27397537532843284717451425154707460762073207120))).map Grid.toRows)
private def box23791_4_gram13_run0 : Option (Grid 12) := box23791_4_gram13_run0Rows.map Grid.ofRows
private theorem box23791_4_gram13_run0_eq : (box23791_4_gram11_right.bind (run row23791Orientation.signs 32 0x817474b384b243b2b3828732437174514321731042b871b4b164b273b382b182b6816421649094a7b184b27397537532843284717451425154707460762073207120)) = box23791_4_gram13_run0 := by decide +kernel

private def box23791_4_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_4_gram13_run0.bind (run row23791Orientation.signs 1 0x8174))).map Grid.toRows)
private def box23791_4_gram13_run32 : Option (Grid 12) := box23791_4_gram13_run32Rows.map Grid.ofRows
private theorem box23791_4_gram13_run32_eq : (box23791_4_gram13_run0.bind (run row23791Orientation.signs 1 0x8174)) = box23791_4_gram13_run32 := by decide +kernel

private theorem box23791_4_gram13_run : box23791_4_gram11_right.bind (run row23791Orientation.signs 33 0x817474b384b243b2b3828732437174514321731042b871b4b164b273b382b182b6816421649094a7b184b27397537532843284717451425154707460762073207120) = box23791_4_gram13_run32 :=
  run_from_eq row23791Orientation.signs 32 1 0x817474b384b243b2b3828732437174514321731042b871b4b164b273b382b182b6816421649094a7b184b27397537532843284717451425154707460762073207120 box23791_4_gram13_run0_eq (box23791_4_gram13_run32_eq)

def box23791_4_gram13 : Tree 12 := .close 33 0x817474b384b243b2b3828732437174514321731042b871b4b164b273b382b182b6816421649094a7b184b27397537532843284717451425154707460762073207120
private theorem box23791_4_gram13_checked : box23791_4_gram13.checkToFrom row23791Orientation.signs (fun _ => false) box23791_4_gram11_right = true :=
  Tree.checkToFrom_close_eq box23791_4_gram13_run (by decide +kernel)

def box23791_4_gram11 : Tree 12 := .split 3 0x642142515470 0 7 (106783540294319) box23791_4_gram12 box23791_4_gram13
private theorem box23791_4_gram11_checked : box23791_4_gram11.checkToFrom row23791Orientation.signs (fun _ => false) box23791_4_gram9_right = true :=
  Tree.checkToFrom_split_eq box23791_4_gram11_run box23791_4_gram11_left_eq box23791_4_gram11_right_eq box23791_4_gram12_checked box23791_4_gram13_checked

def box23791_4_gram9 : Tree 12 := .split 66 0x321092839863b3829162635261526052873285327532843281327681648185618261806142519231532150212130732071203210b28791867395a893986387327532813282615321872071826352615281328032548182618061213032107395975361526052753281328261502121307320321073956152853275328132213073203210 0 7 (95800041193185) box23791_4_gram10 box23791_4_gram11
private theorem box23791_4_gram9_checked : box23791_4_gram9.checkToFrom row23791Orientation.signs (fun _ => false) box23791_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box23791_4_gram9_run box23791_4_gram9_left_eq box23791_4_gram9_right_eq box23791_4_gram10_checked box23791_4_gram11_checked

def box23791_4_gram3 : Tree 12 := .split 0 0x0 1 2 (80579323770462) box23791_4_gram4 box23791_4_gram9
private theorem box23791_4_gram3_checked : box23791_4_gram3.checkToFrom row23791Orientation.signs (fun _ => false) box23791_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box23791_4_gram3_run box23791_4_gram3_left_eq box23791_4_gram3_right_eq box23791_4_gram4_checked box23791_4_gram9_checked

def box23791_4_gram1 : Tree 12 := .split 12 0x768171207082806121307395975361527320321021303210 0 7 (73833042990917) box23791_4_gram2 box23791_4_gram3
theorem box23791_4_gram1_checked : box23791_4_gram1.checkToFrom row23791Orientation.signs (fun _ => false) box23791_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box23791_4_gram1_run box23791_4_gram1_left_eq box23791_4_gram1_right_eq box23791_4_gram2_checked box23791_4_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
