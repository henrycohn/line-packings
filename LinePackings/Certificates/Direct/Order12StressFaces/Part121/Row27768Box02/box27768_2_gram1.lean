module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box02.Bounds

/-! # Gram checks for row 27768 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27768_2_gram1_run : box27768_2_gram0_left.bind (run row27768Orientation.signs 0 0x0) = box27768_2_gram0_left :=
  run_from_zero row27768Orientation.signs 0 box27768_2_gram0_left

private def box27768_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_2_gram0_left 0 0 1 2 (82651442371114) false).map Grid.toRows)
private def box27768_2_gram1_left : Option (Grid 12) := box27768_2_gram1_leftRows.map Grid.ofRows
private theorem box27768_2_gram1_left_eq : splitChild? row27768Orientation.signs box27768_2_gram0_left 0 0 1 2 (82651442371114) false = box27768_2_gram1_left := by decide +kernel

private def box27768_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_2_gram0_left 0 0 1 2 (82651442371114) true).map Grid.toRows)
private def box27768_2_gram1_right : Option (Grid 12) := box27768_2_gram1_rightRows.map Grid.ofRows
private theorem box27768_2_gram1_right_eq : splitChild? row27768Orientation.signs box27768_2_gram0_left 0 0 1 2 (82651442371114) true = box27768_2_gram1_right := by decide +kernel

private def box27768_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram1_left.bind (run row27768Orientation.signs 7 0x73a28271a32182a7a27132505210))).map Grid.toRows)
private def box27768_2_gram2_run0 : Option (Grid 12) := box27768_2_gram2_run0Rows.map Grid.ofRows
private theorem box27768_2_gram2_run0_eq : (box27768_2_gram1_left.bind (run row27768Orientation.signs 7 0x73a28271a32182a7a27132505210)) = box27768_2_gram2_run0 := by decide +kernel

private theorem box27768_2_gram2_run : box27768_2_gram1_left.bind (run row27768Orientation.signs 7 0x73a28271a32182a7a27132505210) = box27768_2_gram2_run0 :=
  box27768_2_gram2_run0_eq

private def box27768_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_2_gram2_run0 0 0 0 5 (66588335732533) false).map Grid.toRows)
private def box27768_2_gram2_left : Option (Grid 12) := box27768_2_gram2_leftRows.map Grid.ofRows
private theorem box27768_2_gram2_left_eq : splitChild? row27768Orientation.signs box27768_2_gram2_run0 0 0 0 5 (66588335732533) false = box27768_2_gram2_left := by decide +kernel

private def box27768_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_2_gram2_run0 0 0 0 5 (66588335732533) true).map Grid.toRows)
private def box27768_2_gram2_right : Option (Grid 12) := box27768_2_gram2_rightRows.map Grid.ofRows
private theorem box27768_2_gram2_right_eq : splitChild? row27768Orientation.signs box27768_2_gram2_run0 0 0 0 5 (66588335732533) true = box27768_2_gram2_right := by decide +kernel

private def box27768_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram2_left.bind (run row27768Orientation.signs 32 0x98b698a596a5a68586b48593a983867385a2a382738284726372a952a352763287a1a2717321b4909640954086b982b996b898a582a5b4957364715485938193a983b083925391539053b59263726072b062a952a352635260429832763275328032a271827142314031a32173214350425032502150964086409540913082b9b3a87364b264715470548493a983925390536372a35260529832763275328432803242314031732153215021435092503250215095409053637263527642a27143517321532150213250215095405210))).map Grid.toRows)
private def box27768_2_gram3_run0 : Option (Grid 12) := box27768_2_gram3_run0Rows.map Grid.ofRows
private theorem box27768_2_gram3_run0_eq : (box27768_2_gram2_left.bind (run row27768Orientation.signs 32 0x98b698a596a5a68586b48593a983867385a2a382738284726372a952a352763287a1a2717321b4909640954086b982b996b898a582a5b4957364715485938193a983b083925391539053b59263726072b062a952a352635260429832763275328032a271827142314031a32173214350425032502150964086409540913082b9b3a87364b264715470548493a983925390536372a35260529832763275328432803242314031732153215021435092503250215095409053637263527642a27143517321532150213250215095405210)) = box27768_2_gram3_run0 := by decide +kernel

private def box27768_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram3_run0.bind (run row27768Orientation.signs 32 0x98b698a596a5a68586b48593a983867385a2a382738284726372a952a352763287a1a2717321b4909640954086b982b996b898a582a5b4957364715485938193a983b083925391539053b59263726072b062a952a352635260429832763275328032a271827142314031a32173214350425032502150964086409540913082b9b3a87364b264715470548493a9839253))).map Grid.toRows)
private def box27768_2_gram3_run32 : Option (Grid 12) := box27768_2_gram3_run32Rows.map Grid.ofRows
private theorem box27768_2_gram3_run32_eq : (box27768_2_gram3_run0.bind (run row27768Orientation.signs 32 0x98b698a596a5a68586b48593a983867385a2a382738284726372a952a352763287a1a2717321b4909640954086b982b996b898a582a5b4957364715485938193a983b083925391539053b59263726072b062a952a352635260429832763275328032a271827142314031a32173214350425032502150964086409540913082b9b3a87364b264715470548493a9839253)) = box27768_2_gram3_run32 := by decide +kernel

private def box27768_2_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram3_run32.bind (run row27768Orientation.signs 32 0x98b698a596a5a68586b48593a983867385a2a382738284726372a952a352763287a1a2717321b4909640954086b982b996b898a582a5b4957364715485938193a983b083925391539053b59263726072))).map Grid.toRows)
private def box27768_2_gram3_run64 : Option (Grid 12) := box27768_2_gram3_run64Rows.map Grid.ofRows
private theorem box27768_2_gram3_run64_eq : (box27768_2_gram3_run32.bind (run row27768Orientation.signs 32 0x98b698a596a5a68586b48593a983867385a2a382738284726372a952a352763287a1a2717321b4909640954086b982b996b898a582a5b4957364715485938193a983b083925391539053b59263726072)) = box27768_2_gram3_run64 := by decide +kernel

private def box27768_2_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram3_run64.bind (run row27768Orientation.signs 8 0x98b698a596a5a68586b48593a9838673))).map Grid.toRows)
private def box27768_2_gram3_run96 : Option (Grid 12) := box27768_2_gram3_run96Rows.map Grid.ofRows
private theorem box27768_2_gram3_run96_eq : (box27768_2_gram3_run64.bind (run row27768Orientation.signs 8 0x98b698a596a5a68586b48593a9838673)) = box27768_2_gram3_run96 := by decide +kernel

private theorem box27768_2_gram3_run : box27768_2_gram2_left.bind (run row27768Orientation.signs 104 0x98b698a596a5a68586b48593a983867385a2a382738284726372a952a352763287a1a2717321b4909640954086b982b996b898a582a5b4957364715485938193a983b083925391539053b59263726072b062a952a352635260429832763275328032a271827142314031a32173214350425032502150964086409540913082b9b3a87364b264715470548493a983925390536372a35260529832763275328432803242314031732153215021435092503250215095409053637263527642a27143517321532150213250215095405210) = box27768_2_gram3_run96 :=
  run_from_eq row27768Orientation.signs 32 72 0x98b698a596a5a68586b48593a983867385a2a382738284726372a952a352763287a1a2717321b4909640954086b982b996b898a582a5b4957364715485938193a983b083925391539053b59263726072b062a952a352635260429832763275328032a271827142314031a32173214350425032502150964086409540913082b9b3a87364b264715470548493a983925390536372a35260529832763275328432803242314031732153215021435092503250215095409053637263527642a27143517321532150213250215095405210 box27768_2_gram3_run0_eq (run_from_eq row27768Orientation.signs 32 40 0x98b698a596a5a68586b48593a983867385a2a382738284726372a952a352763287a1a2717321b4909640954086b982b996b898a582a5b4957364715485938193a983b083925391539053b59263726072b062a952a352635260429832763275328032a271827142314031a32173214350425032502150964086409540913082b9b3a87364b264715470548493a9839253 box27768_2_gram3_run32_eq (run_from_eq row27768Orientation.signs 32 8 0x98b698a596a5a68586b48593a983867385a2a382738284726372a952a352763287a1a2717321b4909640954086b982b996b898a582a5b4957364715485938193a983b083925391539053b59263726072 box27768_2_gram3_run64_eq (box27768_2_gram3_run96_eq)))

def box27768_2_gram3 : Tree 12 := .close 104 0x98b698a596a5a68586b48593a983867385a2a382738284726372a952a352763287a1a2717321b4909640954086b982b996b898a582a5b4957364715485938193a983b083925391539053b59263726072b062a952a352635260429832763275328032a271827142314031a32173214350425032502150964086409540913082b9b3a87364b264715470548493a983925390536372a35260529832763275328432803242314031732153215021435092503250215095409053637263527642a27143517321532150213250215095405210
private theorem box27768_2_gram3_checked : box27768_2_gram3.checkToFrom row27768Orientation.signs (fun _ => false) box27768_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box27768_2_gram3_run (by decide +kernel)

private def box27768_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram2_right.bind (run row27768Orientation.signs 1 0x4350))).map Grid.toRows)
private def box27768_2_gram4_run0 : Option (Grid 12) := box27768_2_gram4_run0Rows.map Grid.ofRows
private theorem box27768_2_gram4_run0_eq : (box27768_2_gram2_right.bind (run row27768Orientation.signs 1 0x4350)) = box27768_2_gram4_run0 := by decide +kernel

private theorem box27768_2_gram4_run : box27768_2_gram2_right.bind (run row27768Orientation.signs 1 0x4350) = box27768_2_gram4_run0 :=
  box27768_2_gram4_run0_eq

private def box27768_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_2_gram4_run0 0 0 1 2 (49202486147500) false).map Grid.toRows)
private def box27768_2_gram4_left : Option (Grid 12) := box27768_2_gram4_leftRows.map Grid.ofRows
private theorem box27768_2_gram4_left_eq : splitChild? row27768Orientation.signs box27768_2_gram4_run0 0 0 1 2 (49202486147500) false = box27768_2_gram4_left := by decide +kernel

private def box27768_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_2_gram4_run0 0 0 1 2 (49202486147500) true).map Grid.toRows)
private def box27768_2_gram4_right : Option (Grid 12) := box27768_2_gram4_rightRows.map Grid.ofRows
private theorem box27768_2_gram4_right_eq : splitChild? row27768Orientation.signs box27768_2_gram4_run0 0 0 1 2 (49202486147500) true = box27768_2_gram4_right := by decide +kernel

private def box27768_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram4_left.bind (run row27768Orientation.signs 32 0x82b6b285859385a286b998b682b69640864086b996b8607298409640864070846084847282b68490864090536072843270815321802184903250b264849364726052983282a1a271425140518021502192505210))).map Grid.toRows)
private def box27768_2_gram5_run0 : Option (Grid 12) := box27768_2_gram5_run0Rows.map Grid.ofRows
private theorem box27768_2_gram5_run0_eq : (box27768_2_gram4_left.bind (run row27768Orientation.signs 32 0x82b6b285859385a286b998b682b69640864086b996b8607298409640864070846084847282b68490864090536072843270815321802184903250b264849364726052983282a1a271425140518021502192505210)) = box27768_2_gram5_run0 := by decide +kernel

private def box27768_2_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram5_run0.bind (run row27768Orientation.signs 10 0x82b6b285859385a286b998b682b69640864086b9))).map Grid.toRows)
private def box27768_2_gram5_run32 : Option (Grid 12) := box27768_2_gram5_run32Rows.map Grid.ofRows
private theorem box27768_2_gram5_run32_eq : (box27768_2_gram5_run0.bind (run row27768Orientation.signs 10 0x82b6b285859385a286b998b682b69640864086b9)) = box27768_2_gram5_run32 := by decide +kernel

private theorem box27768_2_gram5_run : box27768_2_gram4_left.bind (run row27768Orientation.signs 42 0x82b6b285859385a286b998b682b69640864086b996b8607298409640864070846084847282b68490864090536072843270815321802184903250b264849364726052983282a1a271425140518021502192505210) = box27768_2_gram5_run32 :=
  run_from_eq row27768Orientation.signs 32 10 0x82b6b285859385a286b998b682b69640864086b996b8607298409640864070846084847282b68490864090536072843270815321802184903250b264849364726052983282a1a271425140518021502192505210 box27768_2_gram5_run0_eq (box27768_2_gram5_run32_eq)

def box27768_2_gram5 : Tree 12 := .close 42 0x82b6b285859385a286b998b682b69640864086b996b8607298409640864070846084847282b68490864090536072843270815321802184903250b264849364726052983282a1a271425140518021502192505210
private theorem box27768_2_gram5_checked : box27768_2_gram5.checkToFrom row27768Orientation.signs (fun _ => false) box27768_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box27768_2_gram5_run (by decide +kernel)

private def box27768_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram4_right.bind (run row27768Orientation.signs 3 0x637273213210))).map Grid.toRows)
private def box27768_2_gram6_run0 : Option (Grid 12) := box27768_2_gram6_run0Rows.map Grid.ofRows
private theorem box27768_2_gram6_run0_eq : (box27768_2_gram4_right.bind (run row27768Orientation.signs 3 0x637273213210)) = box27768_2_gram6_run0 := by decide +kernel

private theorem box27768_2_gram6_run : box27768_2_gram4_right.bind (run row27768Orientation.signs 3 0x637273213210) = box27768_2_gram6_run0 :=
  box27768_2_gram6_run0_eq

private def box27768_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_2_gram6_run0 0 0 0 5 (89639644920329) false).map Grid.toRows)
private def box27768_2_gram6_left : Option (Grid 12) := box27768_2_gram6_leftRows.map Grid.ofRows
private theorem box27768_2_gram6_left_eq : splitChild? row27768Orientation.signs box27768_2_gram6_run0 0 0 0 5 (89639644920329) false = box27768_2_gram6_left := by decide +kernel

private def box27768_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_2_gram6_run0 0 0 0 5 (89639644920329) true).map Grid.toRows)
private def box27768_2_gram6_right : Option (Grid 12) := box27768_2_gram6_rightRows.map Grid.ofRows
private theorem box27768_2_gram6_right_eq : splitChild? row27768Orientation.signs box27768_2_gram6_run0 0 0 0 5 (89639644920329) true = box27768_2_gram6_right := by decide +kernel

private def box27768_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram6_left.bind (run row27768Orientation.signs 32 0x82b9608481939053607298328432803287a182717081849082b9915481939832803287a1827192509150954082b981939053983287a18271925091509540849381939053983287a1827192509150954091548193905398329250915095409130b264925390534051423143503250954053105210))).map Grid.toRows)
private def box27768_2_gram7_run0 : Option (Grid 12) := box27768_2_gram7_run0Rows.map Grid.ofRows
private theorem box27768_2_gram7_run0_eq : (box27768_2_gram6_left.bind (run row27768Orientation.signs 32 0x82b9608481939053607298328432803287a182717081849082b9915481939832803287a1827192509150954082b981939053983287a18271925091509540849381939053983287a1827192509150954091548193905398329250915095409130b264925390534051423143503250954053105210)) = box27768_2_gram7_run0 := by decide +kernel

private def box27768_2_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram7_run0.bind (run row27768Orientation.signs 26 0x82b9608481939053607298328432803287a182717081849082b9915481939832803287a1827192509150954082b9819390539832))).map Grid.toRows)
private def box27768_2_gram7_run32 : Option (Grid 12) := box27768_2_gram7_run32Rows.map Grid.ofRows
private theorem box27768_2_gram7_run32_eq : (box27768_2_gram7_run0.bind (run row27768Orientation.signs 26 0x82b9608481939053607298328432803287a182717081849082b9915481939832803287a1827192509150954082b9819390539832)) = box27768_2_gram7_run32 := by decide +kernel

private theorem box27768_2_gram7_run : box27768_2_gram6_left.bind (run row27768Orientation.signs 58 0x82b9608481939053607298328432803287a182717081849082b9915481939832803287a1827192509150954082b981939053983287a18271925091509540849381939053983287a1827192509150954091548193905398329250915095409130b264925390534051423143503250954053105210) = box27768_2_gram7_run32 :=
  run_from_eq row27768Orientation.signs 32 26 0x82b9608481939053607298328432803287a182717081849082b9915481939832803287a1827192509150954082b981939053983287a18271925091509540849381939053983287a1827192509150954091548193905398329250915095409130b264925390534051423143503250954053105210 box27768_2_gram7_run0_eq (box27768_2_gram7_run32_eq)

private def box27768_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_2_gram7_run32 0 0 1 2 (65926964259307) false).map Grid.toRows)
private def box27768_2_gram7_left : Option (Grid 12) := box27768_2_gram7_leftRows.map Grid.ofRows
private theorem box27768_2_gram7_left_eq : splitChild? row27768Orientation.signs box27768_2_gram7_run32 0 0 1 2 (65926964259307) false = box27768_2_gram7_left := by decide +kernel

private def box27768_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_2_gram7_run32 0 0 1 2 (65926964259307) true).map Grid.toRows)
private def box27768_2_gram7_right : Option (Grid 12) := box27768_2_gram7_rightRows.map Grid.ofRows
private theorem box27768_2_gram7_right_eq : splitChild? row27768Orientation.signs box27768_2_gram7_run32 0 0 1 2 (65926964259307) true = box27768_2_gram7_right := by decide +kernel

private def box27768_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram7_left.bind (run row27768Orientation.signs 32 0x82b6b28585a2a2718271864086b982b996b886a5b264715485938193a6539253647263726072a35260527642983275328432803287a1a271827142514231a32173215321702184909250964052103210))).map Grid.toRows)
private def box27768_2_gram8_run0 : Option (Grid 12) := box27768_2_gram8_run0Rows.map Grid.ofRows
private theorem box27768_2_gram8_run0_eq : (box27768_2_gram7_left.bind (run row27768Orientation.signs 32 0x82b6b28585a2a2718271864086b982b996b886a5b264715485938193a6539253647263726072a35260527642983275328432803287a1a271827142514231a32173215321702184909250964052103210)) = box27768_2_gram8_run0 := by decide +kernel

private def box27768_2_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram8_run0.bind (run row27768Orientation.signs 8 0x82b6b28585a2a2718271864086b982b9))).map Grid.toRows)
private def box27768_2_gram8_run32 : Option (Grid 12) := box27768_2_gram8_run32Rows.map Grid.ofRows
private theorem box27768_2_gram8_run32_eq : (box27768_2_gram8_run0.bind (run row27768Orientation.signs 8 0x82b6b28585a2a2718271864086b982b9)) = box27768_2_gram8_run32 := by decide +kernel

private theorem box27768_2_gram8_run : box27768_2_gram7_left.bind (run row27768Orientation.signs 40 0x82b6b28585a2a2718271864086b982b996b886a5b264715485938193a6539253647263726072a35260527642983275328432803287a1a271827142514231a32173215321702184909250964052103210) = box27768_2_gram8_run32 :=
  run_from_eq row27768Orientation.signs 32 8 0x82b6b28585a2a2718271864086b982b996b886a5b264715485938193a6539253647263726072a35260527642983275328432803287a1a271827142514231a32173215321702184909250964052103210 box27768_2_gram8_run0_eq (box27768_2_gram8_run32_eq)

def box27768_2_gram8 : Tree 12 := .close 40 0x82b6b28585a2a2718271864086b982b996b886a5b264715485938193a6539253647263726072a35260527642983275328432803287a1a271827142514231a32173215321702184909250964052103210
private theorem box27768_2_gram8_checked : box27768_2_gram8.checkToFrom row27768Orientation.signs (fun _ => false) box27768_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box27768_2_gram8_run (by decide +kernel)

private def box27768_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram7_right.bind (run row27768Orientation.signs 32 0x409898b68476763263219650864086b996b86187905363726072983276328432803287a18271732163217021849096508640954082b9618760847154819392539053637260727642983275328432803287a182714251732153217021849052103210))).map Grid.toRows)
private def box27768_2_gram9_run0 : Option (Grid 12) := box27768_2_gram9_run0Rows.map Grid.ofRows
private theorem box27768_2_gram9_run0_eq : (box27768_2_gram7_right.bind (run row27768Orientation.signs 32 0x409898b68476763263219650864086b996b86187905363726072983276328432803287a18271732163217021849096508640954082b9618760847154819392539053637260727642983275328432803287a182714251732153217021849052103210)) = box27768_2_gram9_run0 := by decide +kernel

private def box27768_2_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram9_run0.bind (run row27768Orientation.signs 17 0x409898b68476763263219650864086b996b861879053637260729832763284328032))).map Grid.toRows)
private def box27768_2_gram9_run32 : Option (Grid 12) := box27768_2_gram9_run32Rows.map Grid.ofRows
private theorem box27768_2_gram9_run32_eq : (box27768_2_gram9_run0.bind (run row27768Orientation.signs 17 0x409898b68476763263219650864086b996b861879053637260729832763284328032)) = box27768_2_gram9_run32 := by decide +kernel

private theorem box27768_2_gram9_run : box27768_2_gram7_right.bind (run row27768Orientation.signs 49 0x409898b68476763263219650864086b996b86187905363726072983276328432803287a18271732163217021849096508640954082b9618760847154819392539053637260727642983275328432803287a182714251732153217021849052103210) = box27768_2_gram9_run32 :=
  run_from_eq row27768Orientation.signs 32 17 0x409898b68476763263219650864086b996b86187905363726072983276328432803287a18271732163217021849096508640954082b9618760847154819392539053637260727642983275328432803287a182714251732153217021849052103210 box27768_2_gram9_run0_eq (box27768_2_gram9_run32_eq)

def box27768_2_gram9 : Tree 12 := .close 49 0x409898b68476763263219650864086b996b86187905363726072983276328432803287a18271732163217021849096508640954082b9618760847154819392539053637260727642983275328432803287a182714251732153217021849052103210
private theorem box27768_2_gram9_checked : box27768_2_gram9.checkToFrom row27768Orientation.signs (fun _ => false) box27768_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box27768_2_gram9_run (by decide +kernel)

def box27768_2_gram7 : Tree 12 := .split 58 0x82b9608481939053607298328432803287a182717081849082b9915481939832803287a1827192509150954082b981939053983287a18271925091509540849381939053983287a1827192509150954091548193905398329250915095409130b264925390534051423143503250954053105210 1 2 (65926964259307) box27768_2_gram8 box27768_2_gram9
private theorem box27768_2_gram7_checked : box27768_2_gram7.checkToFrom row27768Orientation.signs (fun _ => false) box27768_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box27768_2_gram7_run box27768_2_gram7_left_eq box27768_2_gram7_right_eq box27768_2_gram8_checked box27768_2_gram9_checked

private def box27768_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram6_right.bind (run row27768Orientation.signs 8 0x90539540905395409053405143505310))).map Grid.toRows)
private def box27768_2_gram10_run0 : Option (Grid 12) := box27768_2_gram10_run0Rows.map Grid.ofRows
private theorem box27768_2_gram10_run0_eq : (box27768_2_gram6_right.bind (run row27768Orientation.signs 8 0x90539540905395409053405143505310)) = box27768_2_gram10_run0 := by decide +kernel

private theorem box27768_2_gram10_run : box27768_2_gram6_right.bind (run row27768Orientation.signs 8 0x90539540905395409053405143505310) = box27768_2_gram10_run0 :=
  box27768_2_gram10_run0_eq

private def box27768_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_2_gram10_run0 0 0 1 2 (65926964259307) false).map Grid.toRows)
private def box27768_2_gram10_left : Option (Grid 12) := box27768_2_gram10_leftRows.map Grid.ofRows
private theorem box27768_2_gram10_left_eq : splitChild? row27768Orientation.signs box27768_2_gram10_run0 0 0 1 2 (65926964259307) false = box27768_2_gram10_left := by decide +kernel

private def box27768_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_2_gram10_run0 0 0 1 2 (65926964259307) true).map Grid.toRows)
private def box27768_2_gram10_right : Option (Grid 12) := box27768_2_gram10_rightRows.map Grid.ofRows
private theorem box27768_2_gram10_right_eq : splitChild? row27768Orientation.signs box27768_2_gram10_run0 0 0 1 2 (65926964259307) true = box27768_2_gram10_right := by decide +kernel

private def box27768_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram10_left.bind (run row27768Orientation.signs 32 0x96b890536372983286219540618782b686a585939253905360729832a6217621a32170219540b26492539053615260527642703282a1a27142517321532152103210))).map Grid.toRows)
private def box27768_2_gram11_run0 : Option (Grid 12) := box27768_2_gram11_run0Rows.map Grid.ofRows
private theorem box27768_2_gram11_run0_eq : (box27768_2_gram10_left.bind (run row27768Orientation.signs 32 0x96b890536372983286219540618782b686a585939253905360729832a6217621a32170219540b26492539053615260527642703282a1a27142517321532152103210)) = box27768_2_gram11_run0 := by decide +kernel

private def box27768_2_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram11_run0.bind (run row27768Orientation.signs 1 0x96b8))).map Grid.toRows)
private def box27768_2_gram11_run32 : Option (Grid 12) := box27768_2_gram11_run32Rows.map Grid.ofRows
private theorem box27768_2_gram11_run32_eq : (box27768_2_gram11_run0.bind (run row27768Orientation.signs 1 0x96b8)) = box27768_2_gram11_run32 := by decide +kernel

private theorem box27768_2_gram11_run : box27768_2_gram10_left.bind (run row27768Orientation.signs 33 0x96b890536372983286219540618782b686a585939253905360729832a6217621a32170219540b26492539053615260527642703282a1a27142517321532152103210) = box27768_2_gram11_run32 :=
  run_from_eq row27768Orientation.signs 32 1 0x96b890536372983286219540618782b686a585939253905360729832a6217621a32170219540b26492539053615260527642703282a1a27142517321532152103210 box27768_2_gram11_run0_eq (box27768_2_gram11_run32_eq)

private def box27768_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_2_gram11_run32 0 0 0 5 (101165299514227) false).map Grid.toRows)
private def box27768_2_gram11_left : Option (Grid 12) := box27768_2_gram11_leftRows.map Grid.ofRows
private theorem box27768_2_gram11_left_eq : splitChild? row27768Orientation.signs box27768_2_gram11_run32 0 0 0 5 (101165299514227) false = box27768_2_gram11_left := by decide +kernel

private def box27768_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_2_gram11_run32 0 0 0 5 (101165299514227) true).map Grid.toRows)
private def box27768_2_gram11_right : Option (Grid 12) := box27768_2_gram11_rightRows.map Grid.ofRows
private theorem box27768_2_gram11_right_eq : splitChild? row27768Orientation.signs box27768_2_gram11_run32 0 0 0 5 (101165299514227) true = box27768_2_gram11_right := by decide +kernel

private def box27768_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram11_left.bind (run row27768Orientation.signs 32 0x328686a582656384859384938472986287a182a1a271a621965043509250954086b996b863a898b682b686a5a685b2647154859381939253905391436352615260529832753240514231a6219650435092506150954053105210))).map Grid.toRows)
private def box27768_2_gram12_run0 : Option (Grid 12) := box27768_2_gram12_run0Rows.map Grid.ofRows
private theorem box27768_2_gram12_run0_eq : (box27768_2_gram11_left.bind (run row27768Orientation.signs 32 0x328686a582656384859384938472986287a182a1a271a621965043509250954086b996b863a898b682b686a5a685b2647154859381939253905391436352615260529832753240514231a6219650435092506150954053105210)) = box27768_2_gram12_run0 := by decide +kernel

private def box27768_2_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram12_run0.bind (run row27768Orientation.signs 13 0x328686a582656384859384938472986287a182a1a271a6219650))).map Grid.toRows)
private def box27768_2_gram12_run32 : Option (Grid 12) := box27768_2_gram12_run32Rows.map Grid.ofRows
private theorem box27768_2_gram12_run32_eq : (box27768_2_gram12_run0.bind (run row27768Orientation.signs 13 0x328686a582656384859384938472986287a182a1a271a6219650)) = box27768_2_gram12_run32 := by decide +kernel

private theorem box27768_2_gram12_run : box27768_2_gram11_left.bind (run row27768Orientation.signs 45 0x328686a582656384859384938472986287a182a1a271a621965043509250954086b996b863a898b682b686a5a685b2647154859381939253905391436352615260529832753240514231a6219650435092506150954053105210) = box27768_2_gram12_run32 :=
  run_from_eq row27768Orientation.signs 32 13 0x328686a582656384859384938472986287a182a1a271a621965043509250954086b996b863a898b682b686a5a685b2647154859381939253905391436352615260529832753240514231a6219650435092506150954053105210 box27768_2_gram12_run0_eq (box27768_2_gram12_run32_eq)

def box27768_2_gram12 : Tree 12 := .close 45 0x328686a582656384859384938472986287a182a1a271a621965043509250954086b996b863a898b682b686a5a685b2647154859381939253905391436352615260529832753240514231a6219650435092506150954053105210
private theorem box27768_2_gram12_checked : box27768_2_gram12.checkToFrom row27768Orientation.signs (fun _ => false) box27768_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box27768_2_gram12_run (by decide +kernel)

private def box27768_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram11_right.bind (run row27768Orientation.signs 13 0x816281328261862186b996b898b686a56152a621965061505210))).map Grid.toRows)
private def box27768_2_gram13_run0 : Option (Grid 12) := box27768_2_gram13_run0Rows.map Grid.ofRows
private theorem box27768_2_gram13_run0_eq : (box27768_2_gram11_right.bind (run row27768Orientation.signs 13 0x816281328261862186b996b898b686a56152a621965061505210)) = box27768_2_gram13_run0 := by decide +kernel

private theorem box27768_2_gram13_run : box27768_2_gram11_right.bind (run row27768Orientation.signs 13 0x816281328261862186b996b898b686a56152a621965061505210) = box27768_2_gram13_run0 :=
  box27768_2_gram13_run0_eq

def box27768_2_gram13 : Tree 12 := .close 13 0x816281328261862186b996b898b686a56152a621965061505210
private theorem box27768_2_gram13_checked : box27768_2_gram13.checkToFrom row27768Orientation.signs (fun _ => false) box27768_2_gram11_right = true :=
  Tree.checkToFrom_close_eq box27768_2_gram13_run (by decide +kernel)

def box27768_2_gram11 : Tree 12 := .split 33 0x96b890536372983286219540618782b686a585939253905360729832a6217621a32170219540b26492539053615260527642703282a1a27142517321532152103210 0 5 (101165299514227) box27768_2_gram12 box27768_2_gram13
private theorem box27768_2_gram11_checked : box27768_2_gram11.checkToFrom row27768Orientation.signs (fun _ => false) box27768_2_gram10_left = true :=
  Tree.checkToFrom_split_eq box27768_2_gram11_run box27768_2_gram11_left_eq box27768_2_gram11_right_eq box27768_2_gram12_checked box27768_2_gram13_checked

private def box27768_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram10_right.bind (run row27768Orientation.signs 26 0x7362768186b963b996b8b3a8b39898b6983286717621a321965096409253635261526052764263426042a2714251954052103210))).map Grid.toRows)
private def box27768_2_gram14_run0 : Option (Grid 12) := box27768_2_gram14_run0Rows.map Grid.ofRows
private theorem box27768_2_gram14_run0_eq : (box27768_2_gram10_right.bind (run row27768Orientation.signs 26 0x7362768186b963b996b8b3a8b39898b6983286717621a321965096409253635261526052764263426042a2714251954052103210)) = box27768_2_gram14_run0 := by decide +kernel

private theorem box27768_2_gram14_run : box27768_2_gram10_right.bind (run row27768Orientation.signs 26 0x7362768186b963b996b8b3a8b39898b6983286717621a321965096409253635261526052764263426042a2714251954052103210) = box27768_2_gram14_run0 :=
  box27768_2_gram14_run0_eq

def box27768_2_gram14 : Tree 12 := .close 26 0x7362768186b963b996b8b3a8b39898b6983286717621a321965096409253635261526052764263426042a2714251954052103210
private theorem box27768_2_gram14_checked : box27768_2_gram14.checkToFrom row27768Orientation.signs (fun _ => false) box27768_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box27768_2_gram14_run (by decide +kernel)

def box27768_2_gram10 : Tree 12 := .split 8 0x90539540905395409053405143505310 1 2 (65926964259307) box27768_2_gram11 box27768_2_gram14
private theorem box27768_2_gram10_checked : box27768_2_gram10.checkToFrom row27768Orientation.signs (fun _ => false) box27768_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box27768_2_gram10_run box27768_2_gram10_left_eq box27768_2_gram10_right_eq box27768_2_gram11_checked box27768_2_gram14_checked

def box27768_2_gram6 : Tree 12 := .split 3 0x637273213210 0 5 (89639644920329) box27768_2_gram7 box27768_2_gram10
private theorem box27768_2_gram6_checked : box27768_2_gram6.checkToFrom row27768Orientation.signs (fun _ => false) box27768_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box27768_2_gram6_run box27768_2_gram6_left_eq box27768_2_gram6_right_eq box27768_2_gram7_checked box27768_2_gram10_checked

def box27768_2_gram4 : Tree 12 := .split 1 0x4350 1 2 (49202486147500) box27768_2_gram5 box27768_2_gram6
private theorem box27768_2_gram4_checked : box27768_2_gram4.checkToFrom row27768Orientation.signs (fun _ => false) box27768_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box27768_2_gram4_run box27768_2_gram4_left_eq box27768_2_gram4_right_eq box27768_2_gram5_checked box27768_2_gram6_checked

def box27768_2_gram2 : Tree 12 := .split 7 0x73a28271a32182a7a27132505210 0 5 (66588335732533) box27768_2_gram3 box27768_2_gram4
private theorem box27768_2_gram2_checked : box27768_2_gram2.checkToFrom row27768Orientation.signs (fun _ => false) box27768_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box27768_2_gram2_run box27768_2_gram2_left_eq box27768_2_gram2_right_eq box27768_2_gram3_checked box27768_2_gram4_checked

private def box27768_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram1_right.bind (run row27768Orientation.signs 30 0x63726072803270215021213032108273703273212130321073a27642a2714351a3215321213052103210a28782718231213032102130321021303210))).map Grid.toRows)
private def box27768_2_gram15_run0 : Option (Grid 12) := box27768_2_gram15_run0Rows.map Grid.ofRows
private theorem box27768_2_gram15_run0_eq : (box27768_2_gram1_right.bind (run row27768Orientation.signs 30 0x63726072803270215021213032108273703273212130321073a27642a2714351a3215321213052103210a28782718231213032102130321021303210)) = box27768_2_gram15_run0 := by decide +kernel

private theorem box27768_2_gram15_run : box27768_2_gram1_right.bind (run row27768Orientation.signs 30 0x63726072803270215021213032108273703273212130321073a27642a2714351a3215321213052103210a28782718231213032102130321021303210) = box27768_2_gram15_run0 :=
  box27768_2_gram15_run0_eq

private def box27768_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_2_gram15_run0 0 0 0 5 (66800224567968) false).map Grid.toRows)
private def box27768_2_gram15_left : Option (Grid 12) := box27768_2_gram15_leftRows.map Grid.ofRows
private theorem box27768_2_gram15_left_eq : splitChild? row27768Orientation.signs box27768_2_gram15_run0 0 0 0 5 (66800224567968) false = box27768_2_gram15_left := by decide +kernel

private def box27768_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_2_gram15_run0 0 0 0 5 (66800224567968) true).map Grid.toRows)
private def box27768_2_gram15_right : Option (Grid 12) := box27768_2_gram15_rightRows.map Grid.ofRows
private theorem box27768_2_gram15_right_eq : splitChild? row27768Orientation.signs box27768_2_gram15_run0 0 0 0 5 (66800224567968) true = box27768_2_gram15_right := by decide +kernel

private def box27768_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram15_left.bind (run row27768Orientation.signs 32 0x327676838763638263728632763287a1732186b982b996b8638798b698329640864086b996b8b2647154809386738273925390536372607260429832763275328432803287a14231403173217021849043509640954082b9715484938093827392539053607260429832753287a1423140317321702143509540b264715492539053635275324351425140315321435095405210))).map Grid.toRows)
private def box27768_2_gram16_run0 : Option (Grid 12) := box27768_2_gram16_run0Rows.map Grid.ofRows
private theorem box27768_2_gram16_run0_eq : (box27768_2_gram15_left.bind (run row27768Orientation.signs 32 0x327676838763638263728632763287a1732186b982b996b8638798b698329640864086b996b8b2647154809386738273925390536372607260429832763275328432803287a14231403173217021849043509640954082b9715484938093827392539053607260429832753287a1423140317321702143509540b264715492539053635275324351425140315321435095405210)) = box27768_2_gram16_run0 := by decide +kernel

private def box27768_2_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram16_run0.bind (run row27768Orientation.signs 32 0x327676838763638263728632763287a1732186b982b996b8638798b698329640864086b996b8b2647154809386738273925390536372607260429832763275328432803287a14231403173217021849043509640))).map Grid.toRows)
private def box27768_2_gram16_run32 : Option (Grid 12) := box27768_2_gram16_run32Rows.map Grid.ofRows
private theorem box27768_2_gram16_run32_eq : (box27768_2_gram16_run0.bind (run row27768Orientation.signs 32 0x327676838763638263728632763287a1732186b982b996b8638798b698329640864086b996b8b2647154809386738273925390536372607260429832763275328432803287a14231403173217021849043509640)) = box27768_2_gram16_run32 := by decide +kernel

private def box27768_2_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram16_run32.bind (run row27768Orientation.signs 10 0x327676838763638263728632763287a1732186b9))).map Grid.toRows)
private def box27768_2_gram16_run64 : Option (Grid 12) := box27768_2_gram16_run64Rows.map Grid.ofRows
private theorem box27768_2_gram16_run64_eq : (box27768_2_gram16_run32.bind (run row27768Orientation.signs 10 0x327676838763638263728632763287a1732186b9)) = box27768_2_gram16_run64 := by decide +kernel

private theorem box27768_2_gram16_run : box27768_2_gram15_left.bind (run row27768Orientation.signs 74 0x327676838763638263728632763287a1732186b982b996b8638798b698329640864086b996b8b2647154809386738273925390536372607260429832763275328432803287a14231403173217021849043509640954082b9715484938093827392539053607260429832753287a1423140317321702143509540b264715492539053635275324351425140315321435095405210) = box27768_2_gram16_run64 :=
  run_from_eq row27768Orientation.signs 32 42 0x327676838763638263728632763287a1732186b982b996b8638798b698329640864086b996b8b2647154809386738273925390536372607260429832763275328432803287a14231403173217021849043509640954082b9715484938093827392539053607260429832753287a1423140317321702143509540b264715492539053635275324351425140315321435095405210 box27768_2_gram16_run0_eq (run_from_eq row27768Orientation.signs 32 10 0x327676838763638263728632763287a1732186b982b996b8638798b698329640864086b996b8b2647154809386738273925390536372607260429832763275328432803287a14231403173217021849043509640 box27768_2_gram16_run32_eq (box27768_2_gram16_run64_eq))

def box27768_2_gram16 : Tree 12 := .close 74 0x327676838763638263728632763287a1732186b982b996b8638798b698329640864086b996b8b2647154809386738273925390536372607260429832763275328432803287a14231403173217021849043509640954082b9715484938093827392539053607260429832753287a1423140317321702143509540b264715492539053635275324351425140315321435095405210
private theorem box27768_2_gram16_checked : box27768_2_gram16.checkToFrom row27768Orientation.signs (fun _ => false) box27768_2_gram15_left = true :=
  Tree.checkToFrom_close_eq box27768_2_gram16_run (by decide +kernel)

private def box27768_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram15_right.bind (run row27768Orientation.signs 11 0x86408490849398324350925360424251405153215210))).map Grid.toRows)
private def box27768_2_gram17_run0 : Option (Grid 12) := box27768_2_gram17_run0Rows.map Grid.ofRows
private theorem box27768_2_gram17_run0_eq : (box27768_2_gram15_right.bind (run row27768Orientation.signs 11 0x86408490849398324350925360424251405153215210)) = box27768_2_gram17_run0 := by decide +kernel

private theorem box27768_2_gram17_run : box27768_2_gram15_right.bind (run row27768Orientation.signs 11 0x86408490849398324350925360424251405153215210) = box27768_2_gram17_run0 :=
  box27768_2_gram17_run0_eq

private def box27768_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_2_gram17_run0 0 0 0 5 (89745589338047) false).map Grid.toRows)
private def box27768_2_gram17_left : Option (Grid 12) := box27768_2_gram17_leftRows.map Grid.ofRows
private theorem box27768_2_gram17_left_eq : splitChild? row27768Orientation.signs box27768_2_gram17_run0 0 0 0 5 (89745589338047) false = box27768_2_gram17_left := by decide +kernel

private def box27768_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_2_gram17_run0 0 0 0 5 (89745589338047) true).map Grid.toRows)
private def box27768_2_gram17_right : Option (Grid 12) := box27768_2_gram17_rightRows.map Grid.ofRows
private theorem box27768_2_gram17_right_eq : splitChild? row27768Orientation.signs box27768_2_gram17_run0 0 0 0 5 (89745589338047) true = box27768_2_gram17_right := by decide +kernel

private def box27768_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram17_left.bind (run row27768Orientation.signs 17 0x86b996b898b698329650964086409540925390536052843240514231435095405210))).map Grid.toRows)
private def box27768_2_gram18_run0 : Option (Grid 12) := box27768_2_gram18_run0Rows.map Grid.ofRows
private theorem box27768_2_gram18_run0_eq : (box27768_2_gram17_left.bind (run row27768Orientation.signs 17 0x86b996b898b698329650964086409540925390536052843240514231435095405210)) = box27768_2_gram18_run0 := by decide +kernel

private theorem box27768_2_gram18_run : box27768_2_gram17_left.bind (run row27768Orientation.signs 17 0x86b996b898b698329650964086409540925390536052843240514231435095405210) = box27768_2_gram18_run0 :=
  box27768_2_gram18_run0_eq

def box27768_2_gram18 : Tree 12 := .close 17 0x86b996b898b698329650964086409540925390536052843240514231435095405210
private theorem box27768_2_gram18_checked : box27768_2_gram18.checkToFrom row27768Orientation.signs (fun _ => false) box27768_2_gram17_left = true :=
  Tree.checkToFrom_close_eq box27768_2_gram18_run (by decide +kernel)

private def box27768_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_2_gram17_right.bind (run row27768Orientation.signs 25 0x63b996b8b39898b68671762163219840964084a5a47580648573905361526052753284324251405186214350615053105210))).map Grid.toRows)
private def box27768_2_gram19_run0 : Option (Grid 12) := box27768_2_gram19_run0Rows.map Grid.ofRows
private theorem box27768_2_gram19_run0_eq : (box27768_2_gram17_right.bind (run row27768Orientation.signs 25 0x63b996b8b39898b68671762163219840964084a5a47580648573905361526052753284324251405186214350615053105210)) = box27768_2_gram19_run0 := by decide +kernel

private theorem box27768_2_gram19_run : box27768_2_gram17_right.bind (run row27768Orientation.signs 25 0x63b996b8b39898b68671762163219840964084a5a47580648573905361526052753284324251405186214350615053105210) = box27768_2_gram19_run0 :=
  box27768_2_gram19_run0_eq

def box27768_2_gram19 : Tree 12 := .close 25 0x63b996b8b39898b68671762163219840964084a5a47580648573905361526052753284324251405186214350615053105210
private theorem box27768_2_gram19_checked : box27768_2_gram19.checkToFrom row27768Orientation.signs (fun _ => false) box27768_2_gram17_right = true :=
  Tree.checkToFrom_close_eq box27768_2_gram19_run (by decide +kernel)

def box27768_2_gram17 : Tree 12 := .split 11 0x86408490849398324350925360424251405153215210 0 5 (89745589338047) box27768_2_gram18 box27768_2_gram19
private theorem box27768_2_gram17_checked : box27768_2_gram17.checkToFrom row27768Orientation.signs (fun _ => false) box27768_2_gram15_right = true :=
  Tree.checkToFrom_split_eq box27768_2_gram17_run box27768_2_gram17_left_eq box27768_2_gram17_right_eq box27768_2_gram18_checked box27768_2_gram19_checked

def box27768_2_gram15 : Tree 12 := .split 30 0x63726072803270215021213032108273703273212130321073a27642a2714351a3215321213052103210a28782718231213032102130321021303210 0 5 (66800224567968) box27768_2_gram16 box27768_2_gram17
private theorem box27768_2_gram15_checked : box27768_2_gram15.checkToFrom row27768Orientation.signs (fun _ => false) box27768_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box27768_2_gram15_run box27768_2_gram15_left_eq box27768_2_gram15_right_eq box27768_2_gram16_checked box27768_2_gram17_checked

def box27768_2_gram1 : Tree 12 := .split 0 0x0 1 2 (82651442371114) box27768_2_gram2 box27768_2_gram15
theorem box27768_2_gram1_checked : box27768_2_gram1.checkToFrom row27768Orientation.signs (fun _ => false) box27768_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27768_2_gram1_run box27768_2_gram1_left_eq box27768_2_gram1_right_eq box27768_2_gram2_checked box27768_2_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
