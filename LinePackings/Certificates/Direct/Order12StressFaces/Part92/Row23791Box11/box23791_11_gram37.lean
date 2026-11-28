module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box11.Bounds

/-! # Gram checks for row 23791 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box23791_11_gram37_run : box23791_11_gram36_left.bind (run row23791Orientation.signs 0 0x0) = box23791_11_gram36_left :=
  run_from_zero row23791Orientation.signs 0 box23791_11_gram36_left

private def box23791_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram36_left 0 0 1 2 (86181868693196) false).map Grid.toRows)
private def box23791_11_gram37_left : Option (Grid 12) := box23791_11_gram37_leftRows.map Grid.ofRows
private theorem box23791_11_gram37_left_eq : splitChild? row23791Orientation.signs box23791_11_gram36_left 0 0 1 2 (86181868693196) false = box23791_11_gram37_left := by decide +kernel

private def box23791_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram36_left 0 0 1 2 (86181868693196) true).map Grid.toRows)
private def box23791_11_gram37_right : Option (Grid 12) := box23791_11_gram37_rightRows.map Grid.ofRows
private theorem box23791_11_gram37_right_eq : splitChild? row23791Orientation.signs box23791_11_gram36_left 0 0 1 2 (86181868693196) true = box23791_11_gram37_right := by decide +kernel

private def box23791_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram37_left.bind (run row23791Orientation.signs 12 0xb18461528132216032106052842150212160605250214210))).map Grid.toRows)
private def box23791_11_gram38_run0 : Option (Grid 12) := box23791_11_gram38_run0Rows.map Grid.ofRows
private theorem box23791_11_gram38_run0_eq : (box23791_11_gram37_left.bind (run row23791Orientation.signs 12 0xb18461528132216032106052842150212160605250214210)) = box23791_11_gram38_run0 := by decide +kernel

private theorem box23791_11_gram38_run : box23791_11_gram37_left.bind (run row23791Orientation.signs 12 0xb18461528132216032106052842150212160605250214210) = box23791_11_gram38_run0 :=
  box23791_11_gram38_run0_eq

private def box23791_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram38_run0 0 0 0 7 (145208240024921) false).map Grid.toRows)
private def box23791_11_gram38_left : Option (Grid 12) := box23791_11_gram38_leftRows.map Grid.ofRows
private theorem box23791_11_gram38_left_eq : splitChild? row23791Orientation.signs box23791_11_gram38_run0 0 0 0 7 (145208240024921) false = box23791_11_gram38_left := by decide +kernel

private def box23791_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram38_run0 0 0 0 7 (145208240024921) true).map Grid.toRows)
private def box23791_11_gram38_right : Option (Grid 12) := box23791_11_gram38_rightRows.map Grid.ofRows
private theorem box23791_11_gram38_right_eq : splitChild? row23791Orientation.signs box23791_11_gram38_run0 0 0 0 7 (145208240024921) true = box23791_11_gram38_right := by decide +kernel

private def box23791_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram38_left.bind (run row23791Orientation.signs 2 0xb2876481))).map Grid.toRows)
private def box23791_11_gram39_run0 : Option (Grid 12) := box23791_11_gram39_run0Rows.map Grid.ofRows
private theorem box23791_11_gram39_run0_eq : (box23791_11_gram38_left.bind (run row23791Orientation.signs 2 0xb2876481)) = box23791_11_gram39_run0 := by decide +kernel

private theorem box23791_11_gram39_run : box23791_11_gram38_left.bind (run row23791Orientation.signs 2 0xb2876481) = box23791_11_gram39_run0 :=
  box23791_11_gram39_run0_eq

private def box23791_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram39_run0 0 0 1 2 (73133916978265) false).map Grid.toRows)
private def box23791_11_gram39_left : Option (Grid 12) := box23791_11_gram39_leftRows.map Grid.ofRows
private theorem box23791_11_gram39_left_eq : splitChild? row23791Orientation.signs box23791_11_gram39_run0 0 0 1 2 (73133916978265) false = box23791_11_gram39_left := by decide +kernel

private def box23791_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram39_run0 0 0 1 2 (73133916978265) true).map Grid.toRows)
private def box23791_11_gram39_right : Option (Grid 12) := box23791_11_gram39_rightRows.map Grid.ofRows
private theorem box23791_11_gram39_right_eq : splitChild? row23791Orientation.signs box23791_11_gram39_run0 0 0 1 2 (73133916978265) true = box23791_11_gram39_right := by decide +kernel

private def box23791_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram39_left.bind (run row23791Orientation.signs 32 0x61b4b182b681647174617621649094a771b4b1849083b27398639753b382b182753284328132b271826180619760746071602160762073206410631053109586908398636352605285328132826180613251532150216120))).map Grid.toRows)
private def box23791_11_gram40_run0 : Option (Grid 12) := box23791_11_gram40_run0Rows.map Grid.ofRows
private theorem box23791_11_gram40_run0_eq : (box23791_11_gram39_left.bind (run row23791Orientation.signs 32 0x61b4b182b681647174617621649094a771b4b1849083b27398639753b382b182753284328132b271826180619760746071602160762073206410631053109586908398636352605285328132826180613251532150216120)) = box23791_11_gram40_run0 := by decide +kernel

private def box23791_11_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram40_run0.bind (run row23791Orientation.signs 12 0x61b4b182b681647174617621649094a771b4b1849083b273))).map Grid.toRows)
private def box23791_11_gram40_run32 : Option (Grid 12) := box23791_11_gram40_run32Rows.map Grid.ofRows
private theorem box23791_11_gram40_run32_eq : (box23791_11_gram40_run0.bind (run row23791Orientation.signs 12 0x61b4b182b681647174617621649094a771b4b1849083b273)) = box23791_11_gram40_run32 := by decide +kernel

private theorem box23791_11_gram40_run : box23791_11_gram39_left.bind (run row23791Orientation.signs 44 0x61b4b182b681647174617621649094a771b4b1849083b27398639753b382b182753284328132b271826180619760746071602160762073206410631053109586908398636352605285328132826180613251532150216120) = box23791_11_gram40_run32 :=
  run_from_eq row23791Orientation.signs 32 12 0x61b4b182b681647174617621649094a771b4b1849083b27398639753b382b182753284328132b271826180619760746071602160762073206410631053109586908398636352605285328132826180613251532150216120 box23791_11_gram40_run0_eq (box23791_11_gram40_run32_eq)

def box23791_11_gram40 : Tree 12 := .close 44 0x61b4b182b681647174617621649094a771b4b1849083b27398639753b382b182753284328132b271826180619760746071602160762073206410631053109586908398636352605285328132826180613251532150216120
private theorem box23791_11_gram40_checked : box23791_11_gram40.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram39_left = true :=
  Tree.checkToFrom_close_eq box23791_11_gram40_run (by decide +kernel)

private def box23791_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram39_right.bind (run row23791Orientation.signs 32 0x74a994a797a49753956294817481876194319231762194a7918671b4b184975384b243b2b382b18274814281b271872171b4b18484b2b1829562916284b1826174514251923171b4b184b273b382b1829162813254819283b273b3828532b273b3824281826174519231b273b3828132548182618421b28791869863873285328132826174607620635261527532813282618721642173215321732071203210))).map Grid.toRows)
private def box23791_11_gram41_run0 : Option (Grid 12) := box23791_11_gram41_run0Rows.map Grid.ofRows
private theorem box23791_11_gram41_run0_eq : (box23791_11_gram39_right.bind (run row23791Orientation.signs 32 0x74a994a797a49753956294817481876194319231762194a7918671b4b184975384b243b2b382b18274814281b271872171b4b18484b2b1829562916284b1826174514251923171b4b184b273b382b1829162813254819283b273b3828532b273b3824281826174519231b273b3828132548182618421b28791869863873285328132826174607620635261527532813282618721642173215321732071203210)) = box23791_11_gram41_run0 := by decide +kernel

private def box23791_11_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram41_run0.bind (run row23791Orientation.signs 32 0x74a994a797a49753956294817481876194319231762194a7918671b4b184975384b243b2b382b18274814281b271872171b4b18484b2b1829562916284b1826174514251923171b4b184b273b382b1829162813254819283b273b3828532b273))).map Grid.toRows)
private def box23791_11_gram41_run32 : Option (Grid 12) := box23791_11_gram41_run32Rows.map Grid.ofRows
private theorem box23791_11_gram41_run32_eq : (box23791_11_gram41_run0.bind (run row23791Orientation.signs 32 0x74a994a797a49753956294817481876194319231762194a7918671b4b184975384b243b2b382b18274814281b271872171b4b18484b2b1829562916284b1826174514251923171b4b184b273b382b1829162813254819283b273b3828532b273)) = box23791_11_gram41_run32 := by decide +kernel

private def box23791_11_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram41_run32.bind (run row23791Orientation.signs 16 0x74a994a797a49753956294817481876194319231762194a7918671b4b1849753))).map Grid.toRows)
private def box23791_11_gram41_run64 : Option (Grid 12) := box23791_11_gram41_run64Rows.map Grid.ofRows
private theorem box23791_11_gram41_run64_eq : (box23791_11_gram41_run32.bind (run row23791Orientation.signs 16 0x74a994a797a49753956294817481876194319231762194a7918671b4b1849753)) = box23791_11_gram41_run64 := by decide +kernel

private theorem box23791_11_gram41_run : box23791_11_gram39_right.bind (run row23791Orientation.signs 80 0x74a994a797a49753956294817481876194319231762194a7918671b4b184975384b243b2b382b18274814281b271872171b4b18484b2b1829562916284b1826174514251923171b4b184b273b382b1829162813254819283b273b3828532b273b3824281826174519231b273b3828132548182618421b28791869863873285328132826174607620635261527532813282618721642173215321732071203210) = box23791_11_gram41_run64 :=
  run_from_eq row23791Orientation.signs 32 48 0x74a994a797a49753956294817481876194319231762194a7918671b4b184975384b243b2b382b18274814281b271872171b4b18484b2b1829562916284b1826174514251923171b4b184b273b382b1829162813254819283b273b3828532b273b3824281826174519231b273b3828132548182618421b28791869863873285328132826174607620635261527532813282618721642173215321732071203210 box23791_11_gram41_run0_eq (run_from_eq row23791Orientation.signs 32 16 0x74a994a797a49753956294817481876194319231762194a7918671b4b184975384b243b2b382b18274814281b271872171b4b18484b2b1829562916284b1826174514251923171b4b184b273b382b1829162813254819283b273b3828532b273 box23791_11_gram41_run32_eq (box23791_11_gram41_run64_eq))

def box23791_11_gram41 : Tree 12 := .close 80 0x74a994a797a49753956294817481876194319231762194a7918671b4b184975384b243b2b382b18274814281b271872171b4b18484b2b1829562916284b1826174514251923171b4b184b273b382b1829162813254819283b273b3828532b273b3824281826174519231b273b3828132548182618421b28791869863873285328132826174607620635261527532813282618721642173215321732071203210
private theorem box23791_11_gram41_checked : box23791_11_gram41.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram39_right = true :=
  Tree.checkToFrom_close_eq box23791_11_gram41_run (by decide +kernel)

def box23791_11_gram39 : Tree 12 := .split 2 0xb2876481 1 2 (73133916978265) box23791_11_gram40 box23791_11_gram41
private theorem box23791_11_gram39_checked : box23791_11_gram39.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram38_left = true :=
  Tree.checkToFrom_split_eq box23791_11_gram39_run box23791_11_gram39_left_eq box23791_11_gram39_right_eq box23791_11_gram40_checked box23791_11_gram41_checked

private def box23791_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram38_right.bind (run row23791Orientation.signs 6 0x81328261b287813264818261))).map Grid.toRows)
private def box23791_11_gram42_run0 : Option (Grid 12) := box23791_11_gram42_run0Rows.map Grid.ofRows
private theorem box23791_11_gram42_run0_eq : (box23791_11_gram38_right.bind (run row23791Orientation.signs 6 0x81328261b287813264818261)) = box23791_11_gram42_run0 := by decide +kernel

private theorem box23791_11_gram42_run : box23791_11_gram38_right.bind (run row23791Orientation.signs 6 0x81328261b287813264818261) = box23791_11_gram42_run0 :=
  box23791_11_gram42_run0_eq

private def box23791_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram42_run0 0 0 1 2 (73133916978265) false).map Grid.toRows)
private def box23791_11_gram42_left : Option (Grid 12) := box23791_11_gram42_leftRows.map Grid.ofRows
private theorem box23791_11_gram42_left_eq : splitChild? row23791Orientation.signs box23791_11_gram42_run0 0 0 1 2 (73133916978265) false = box23791_11_gram42_left := by decide +kernel

private def box23791_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram42_run0 0 0 1 2 (73133916978265) true).map Grid.toRows)
private def box23791_11_gram42_right : Option (Grid 12) := box23791_11_gram42_rightRows.map Grid.ofRows
private theorem box23791_11_gram42_right_eq : splitChild? row23791Orientation.signs box23791_11_gram42_run0 0 0 1 2 (73133916978265) true = box23791_11_gram42_right := by decide +kernel

private def box23791_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram42_left.bind (run row23791Orientation.signs 32 0xb382b372b281b27182617321216071b4b18484b2b18260528132b271826150217460716021607620641042b7b184b273b382b182605284328132b27182617351325150217320712061204210))).map Grid.toRows)
private def box23791_11_gram43_run0 : Option (Grid 12) := box23791_11_gram43_run0Rows.map Grid.ofRows
private theorem box23791_11_gram43_run0_eq : (box23791_11_gram42_left.bind (run row23791Orientation.signs 32 0xb382b372b281b27182617321216071b4b18484b2b18260528132b271826150217460716021607620641042b7b184b273b382b182605284328132b27182617351325150217320712061204210)) = box23791_11_gram43_run0 := by decide +kernel

private def box23791_11_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram43_run0.bind (run row23791Orientation.signs 6 0xb382b372b281b27182617321))).map Grid.toRows)
private def box23791_11_gram43_run32 : Option (Grid 12) := box23791_11_gram43_run32Rows.map Grid.ofRows
private theorem box23791_11_gram43_run32_eq : (box23791_11_gram43_run0.bind (run row23791Orientation.signs 6 0xb382b372b281b27182617321)) = box23791_11_gram43_run32 := by decide +kernel

private theorem box23791_11_gram43_run : box23791_11_gram42_left.bind (run row23791Orientation.signs 38 0xb382b372b281b27182617321216071b4b18484b2b18260528132b271826150217460716021607620641042b7b184b273b382b182605284328132b27182617351325150217320712061204210) = box23791_11_gram43_run32 :=
  run_from_eq row23791Orientation.signs 32 6 0xb382b372b281b27182617321216071b4b18484b2b18260528132b271826150217460716021607620641042b7b184b273b382b182605284328132b27182617351325150217320712061204210 box23791_11_gram43_run0_eq (box23791_11_gram43_run32_eq)

def box23791_11_gram43 : Tree 12 := .close 38 0xb382b372b281b27182617321216071b4b18484b2b18260528132b271826150217460716021607620641042b7b184b273b382b182605284328132b27182617351325150217320712061204210
private theorem box23791_11_gram43_checked : box23791_11_gram43.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram42_left = true :=
  Tree.checkToFrom_close_eq box23791_11_gram43_run (by decide +kernel)

private def box23791_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram42_right.bind (run row23791Orientation.signs 32 0x74a994a797a497539562748187619431923176217321918671b4b184928387b284b243b2b382b18291627481428182619231b27384b2b3829162813282619231746091869283b273b3829162813287618261923191869283b2739863b38263526152753281324281b27182617621642173215321732071203210))).map Grid.toRows)
private def box23791_11_gram44_run0 : Option (Grid 12) := box23791_11_gram44_run0Rows.map Grid.ofRows
private theorem box23791_11_gram44_run0_eq : (box23791_11_gram42_right.bind (run row23791Orientation.signs 32 0x74a994a797a497539562748187619431923176217321918671b4b184928387b284b243b2b382b18291627481428182619231b27384b2b3829162813282619231746091869283b273b3829162813287618261923191869283b2739863b38263526152753281324281b27182617621642173215321732071203210)) = box23791_11_gram44_run0 := by decide +kernel

private def box23791_11_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram44_run0.bind (run row23791Orientation.signs 29 0x74a994a797a497539562748187619431923176217321918671b4b184928387b284b243b2b382b18291627481428182619231b27384b2b3829162))).map Grid.toRows)
private def box23791_11_gram44_run32 : Option (Grid 12) := box23791_11_gram44_run32Rows.map Grid.ofRows
private theorem box23791_11_gram44_run32_eq : (box23791_11_gram44_run0.bind (run row23791Orientation.signs 29 0x74a994a797a497539562748187619431923176217321918671b4b184928387b284b243b2b382b18291627481428182619231b27384b2b3829162)) = box23791_11_gram44_run32 := by decide +kernel

private theorem box23791_11_gram44_run : box23791_11_gram42_right.bind (run row23791Orientation.signs 61 0x74a994a797a497539562748187619431923176217321918671b4b184928387b284b243b2b382b18291627481428182619231b27384b2b3829162813282619231746091869283b273b3829162813287618261923191869283b2739863b38263526152753281324281b27182617621642173215321732071203210) = box23791_11_gram44_run32 :=
  run_from_eq row23791Orientation.signs 32 29 0x74a994a797a497539562748187619431923176217321918671b4b184928387b284b243b2b382b18291627481428182619231b27384b2b3829162813282619231746091869283b273b3829162813287618261923191869283b2739863b38263526152753281324281b27182617621642173215321732071203210 box23791_11_gram44_run0_eq (box23791_11_gram44_run32_eq)

def box23791_11_gram44 : Tree 12 := .close 61 0x74a994a797a497539562748187619431923176217321918671b4b184928387b284b243b2b382b18291627481428182619231b27384b2b3829162813282619231746091869283b273b3829162813287618261923191869283b2739863b38263526152753281324281b27182617621642173215321732071203210
private theorem box23791_11_gram44_checked : box23791_11_gram44.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram42_right = true :=
  Tree.checkToFrom_close_eq box23791_11_gram44_run (by decide +kernel)

def box23791_11_gram42 : Tree 12 := .split 6 0x81328261b287813264818261 1 2 (73133916978265) box23791_11_gram43 box23791_11_gram44
private theorem box23791_11_gram42_checked : box23791_11_gram42.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram38_right = true :=
  Tree.checkToFrom_split_eq box23791_11_gram42_run box23791_11_gram42_left_eq box23791_11_gram42_right_eq box23791_11_gram43_checked box23791_11_gram44_checked

def box23791_11_gram38 : Tree 12 := .split 12 0xb18461528132216032106052842150212160605250214210 0 7 (145208240024921) box23791_11_gram39 box23791_11_gram42
private theorem box23791_11_gram38_checked : box23791_11_gram38.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram37_left = true :=
  Tree.checkToFrom_split_eq box23791_11_gram38_run box23791_11_gram38_left_eq box23791_11_gram38_right_eq box23791_11_gram39_checked box23791_11_gram42_checked

private def box23791_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram37_right.bind (run row23791Orientation.signs 32 0x42518421b38254814281826180614251853281328032548182613210b287986363526152605287328132826187217321532150219160213032106152813285618261213071203210615260528132826150212130321061522130321021307320321021303210))).map Grid.toRows)
private def box23791_11_gram45_run0 : Option (Grid 12) := box23791_11_gram45_run0Rows.map Grid.ofRows
private theorem box23791_11_gram45_run0_eq : (box23791_11_gram37_right.bind (run row23791Orientation.signs 32 0x42518421b38254814281826180614251853281328032548182613210b287986363526152605287328132826187217321532150219160213032106152813285618261213071203210615260528132826150212130321061522130321021307320321021303210)) = box23791_11_gram45_run0 := by decide +kernel

private def box23791_11_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram45_run0.bind (run row23791Orientation.signs 19 0x42518421b38254814281826180614251853281328032548182613210b2879863635261526052))).map Grid.toRows)
private def box23791_11_gram45_run32 : Option (Grid 12) := box23791_11_gram45_run32Rows.map Grid.ofRows
private theorem box23791_11_gram45_run32_eq : (box23791_11_gram45_run0.bind (run row23791Orientation.signs 19 0x42518421b38254814281826180614251853281328032548182613210b2879863635261526052)) = box23791_11_gram45_run32 := by decide +kernel

private theorem box23791_11_gram45_run : box23791_11_gram37_right.bind (run row23791Orientation.signs 51 0x42518421b38254814281826180614251853281328032548182613210b287986363526152605287328132826187217321532150219160213032106152813285618261213071203210615260528132826150212130321061522130321021307320321021303210) = box23791_11_gram45_run32 :=
  run_from_eq row23791Orientation.signs 32 19 0x42518421b38254814281826180614251853281328032548182613210b287986363526152605287328132826187217321532150219160213032106152813285618261213071203210615260528132826150212130321061522130321021307320321021303210 box23791_11_gram45_run0_eq (box23791_11_gram45_run32_eq)

private def box23791_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram45_run32 0 0 0 7 (145208240024921) false).map Grid.toRows)
private def box23791_11_gram45_left : Option (Grid 12) := box23791_11_gram45_leftRows.map Grid.ofRows
private theorem box23791_11_gram45_left_eq : splitChild? row23791Orientation.signs box23791_11_gram45_run32 0 0 0 7 (145208240024921) false = box23791_11_gram45_left := by decide +kernel

private def box23791_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram45_run32 0 0 0 7 (145208240024921) true).map Grid.toRows)
private def box23791_11_gram45_right : Option (Grid 12) := box23791_11_gram45_rightRows.map Grid.ofRows
private theorem box23791_11_gram45_right_eq : splitChild? row23791Orientation.signs box23791_11_gram45_run32 0 0 0 7 (145208240024921) true = box23791_11_gram45_right := by decide +kernel

private def box23791_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram45_left.bind (run row23791Orientation.signs 30 0xb27384b2b38284b1b273b382b182b273b382b273b382b273b382b273b382b273b382b273b382b273b382b273b382b273b382b2878732872173217120))).map Grid.toRows)
private def box23791_11_gram46_run0 : Option (Grid 12) := box23791_11_gram46_run0Rows.map Grid.ofRows
private theorem box23791_11_gram46_run0_eq : (box23791_11_gram45_left.bind (run row23791Orientation.signs 30 0xb27384b2b38284b1b273b382b182b273b382b273b382b273b382b273b382b273b382b273b382b273b382b273b382b273b382b2878732872173217120)) = box23791_11_gram46_run0 := by decide +kernel

private theorem box23791_11_gram46_run : box23791_11_gram45_left.bind (run row23791Orientation.signs 30 0xb27384b2b38284b1b273b382b182b273b382b273b382b273b382b273b382b273b382b273b382b273b382b273b382b273b382b2878732872173217120) = box23791_11_gram46_run0 :=
  box23791_11_gram46_run0_eq

private def box23791_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram46_run0 0 0 0 7 (134706094358790) false).map Grid.toRows)
private def box23791_11_gram46_left : Option (Grid 12) := box23791_11_gram46_leftRows.map Grid.ofRows
private theorem box23791_11_gram46_left_eq : splitChild? row23791Orientation.signs box23791_11_gram46_run0 0 0 0 7 (134706094358790) false = box23791_11_gram46_left := by decide +kernel

private def box23791_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram46_run0 0 0 0 7 (134706094358790) true).map Grid.toRows)
private def box23791_11_gram46_right : Option (Grid 12) := box23791_11_gram46_rightRows.map Grid.ofRows
private theorem box23791_11_gram46_right_eq : splitChild? row23791Orientation.signs box23791_11_gram46_run0 0 0 0 7 (134706094358790) true = box23791_11_gram46_right := by decide +kernel

private def box23791_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram46_left.bind (run row23791Orientation.signs 32 0x874074a994a7948697a484b274816481428140616490948094a771b4b27384b2b382b18274816481428140617480b273975384b2b382753264814281872173217120))).map Grid.toRows)
private def box23791_11_gram47_run0 : Option (Grid 12) := box23791_11_gram47_run0Rows.map Grid.ofRows
private theorem box23791_11_gram47_run0_eq : (box23791_11_gram46_left.bind (run row23791Orientation.signs 32 0x874074a994a7948697a484b274816481428140616490948094a771b4b27384b2b382b18274816481428140617480b273975384b2b382753264814281872173217120)) = box23791_11_gram47_run0 := by decide +kernel

private def box23791_11_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram47_run0.bind (run row23791Orientation.signs 1 0x8740))).map Grid.toRows)
private def box23791_11_gram47_run32 : Option (Grid 12) := box23791_11_gram47_run32Rows.map Grid.ofRows
private theorem box23791_11_gram47_run32_eq : (box23791_11_gram47_run0.bind (run row23791Orientation.signs 1 0x8740)) = box23791_11_gram47_run32 := by decide +kernel

private theorem box23791_11_gram47_run : box23791_11_gram46_left.bind (run row23791Orientation.signs 33 0x874074a994a7948697a484b274816481428140616490948094a771b4b27384b2b382b18274816481428140617480b273975384b2b382753264814281872173217120) = box23791_11_gram47_run32 :=
  run_from_eq row23791Orientation.signs 32 1 0x874074a994a7948697a484b274816481428140616490948094a771b4b27384b2b382b18274816481428140617480b273975384b2b382753264814281872173217120 box23791_11_gram47_run0_eq (box23791_11_gram47_run32_eq)

def box23791_11_gram47 : Tree 12 := .close 33 0x874074a994a7948697a484b274816481428140616490948094a771b4b27384b2b382b18274816481428140617480b273975384b2b382753264814281872173217120
private theorem box23791_11_gram47_checked : box23791_11_gram47.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram46_left = true :=
  Tree.checkToFrom_close_eq box23791_11_gram47_run (by decide +kernel)

private def box23791_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram46_right.bind (run row23791Orientation.signs 32 0x73417380874074a994a771b497a4b18484b243b2b3824382b1327481428140616490948094a771b4b184b27384b2b382b18274816481428140617480b273975384b2b38287327532648142818721732173207120))).map Grid.toRows)
private def box23791_11_gram48_run0 : Option (Grid 12) := box23791_11_gram48_run0Rows.map Grid.ofRows
private theorem box23791_11_gram48_run0_eq : (box23791_11_gram46_right.bind (run row23791Orientation.signs 32 0x73417380874074a994a771b497a4b18484b243b2b3824382b1327481428140616490948094a771b4b184b27384b2b382b18274816481428140617480b273975384b2b38287327532648142818721732173207120)) = box23791_11_gram48_run0 := by decide +kernel

private def box23791_11_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram48_run0.bind (run row23791Orientation.signs 10 0x73417380874074a994a771b497a4b18484b243b2))).map Grid.toRows)
private def box23791_11_gram48_run32 : Option (Grid 12) := box23791_11_gram48_run32Rows.map Grid.ofRows
private theorem box23791_11_gram48_run32_eq : (box23791_11_gram48_run0.bind (run row23791Orientation.signs 10 0x73417380874074a994a771b497a4b18484b243b2)) = box23791_11_gram48_run32 := by decide +kernel

private theorem box23791_11_gram48_run : box23791_11_gram46_right.bind (run row23791Orientation.signs 42 0x73417380874074a994a771b497a4b18484b243b2b3824382b1327481428140616490948094a771b4b184b27384b2b382b18274816481428140617480b273975384b2b38287327532648142818721732173207120) = box23791_11_gram48_run32 :=
  run_from_eq row23791Orientation.signs 32 10 0x73417380874074a994a771b497a4b18484b243b2b3824382b1327481428140616490948094a771b4b184b27384b2b382b18274816481428140617480b273975384b2b38287327532648142818721732173207120 box23791_11_gram48_run0_eq (box23791_11_gram48_run32_eq)

def box23791_11_gram48 : Tree 12 := .close 42 0x73417380874074a994a771b497a4b18484b243b2b3824382b1327481428140616490948094a771b4b184b27384b2b382b18274816481428140617480b273975384b2b38287327532648142818721732173207120
private theorem box23791_11_gram48_checked : box23791_11_gram48.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram46_right = true :=
  Tree.checkToFrom_close_eq box23791_11_gram48_run (by decide +kernel)

def box23791_11_gram46 : Tree 12 := .split 30 0xb27384b2b38284b1b273b382b182b273b382b273b382b273b382b273b382b273b382b273b382b273b382b273b382b273b382b2878732872173217120 0 7 (134706094358790) box23791_11_gram47 box23791_11_gram48
private theorem box23791_11_gram46_checked : box23791_11_gram46.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram45_left = true :=
  Tree.checkToFrom_split_eq box23791_11_gram46_run box23791_11_gram46_left_eq box23791_11_gram46_right_eq box23791_11_gram47_checked box23791_11_gram48_checked

private def box23791_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram45_right.bind (run row23791Orientation.signs 32 0x764074a994a797a474816481406176216490946094a771b497a4b18487b284b2b13274816481428140619431b27387b284b243b2b38264814281b27384b2b382b273b382b273975387327532732173207120))).map Grid.toRows)
private def box23791_11_gram49_run0 : Option (Grid 12) := box23791_11_gram49_run0Rows.map Grid.ofRows
private theorem box23791_11_gram49_run0_eq : (box23791_11_gram45_right.bind (run row23791Orientation.signs 32 0x764074a994a797a474816481406176216490946094a771b497a4b18487b284b2b13274816481428140619431b27387b284b243b2b38264814281b27384b2b382b273b382b273975387327532732173207120)) = box23791_11_gram49_run0 := by decide +kernel

private def box23791_11_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram49_run0.bind (run row23791Orientation.signs 9 0x764074a994a797a474816481406176216490))).map Grid.toRows)
private def box23791_11_gram49_run32 : Option (Grid 12) := box23791_11_gram49_run32Rows.map Grid.ofRows
private theorem box23791_11_gram49_run32_eq : (box23791_11_gram49_run0.bind (run row23791Orientation.signs 9 0x764074a994a797a474816481406176216490)) = box23791_11_gram49_run32 := by decide +kernel

private theorem box23791_11_gram49_run : box23791_11_gram45_right.bind (run row23791Orientation.signs 41 0x764074a994a797a474816481406176216490946094a771b497a4b18487b284b2b13274816481428140619431b27387b284b243b2b38264814281b27384b2b382b273b382b273975387327532732173207120) = box23791_11_gram49_run32 :=
  run_from_eq row23791Orientation.signs 32 9 0x764074a994a797a474816481406176216490946094a771b497a4b18487b284b2b13274816481428140619431b27387b284b243b2b38264814281b27384b2b382b273b382b273975387327532732173207120 box23791_11_gram49_run0_eq (box23791_11_gram49_run32_eq)

def box23791_11_gram49 : Tree 12 := .close 41 0x764074a994a797a474816481406176216490946094a771b497a4b18487b284b2b13274816481428140619431b27387b284b243b2b38264814281b27384b2b382b273b382b273975387327532732173207120
private theorem box23791_11_gram49_checked : box23791_11_gram49.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram45_right = true :=
  Tree.checkToFrom_close_eq box23791_11_gram49_run (by decide +kernel)

def box23791_11_gram45 : Tree 12 := .split 51 0x42518421b38254814281826180614251853281328032548182613210b287986363526152605287328132826187217321532150219160213032106152813285618261213071203210615260528132826150212130321061522130321021307320321021303210 0 7 (145208240024921) box23791_11_gram46 box23791_11_gram49
private theorem box23791_11_gram45_checked : box23791_11_gram45.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram37_right = true :=
  Tree.checkToFrom_split_eq box23791_11_gram45_run box23791_11_gram45_left_eq box23791_11_gram45_right_eq box23791_11_gram46_checked box23791_11_gram49_checked

def box23791_11_gram37 : Tree 12 := .split 0 0x0 1 2 (86181868693196) box23791_11_gram38 box23791_11_gram45
theorem box23791_11_gram37_checked : box23791_11_gram37.checkToFrom row23791Orientation.signs (fun _ => false) box23791_11_gram36_left = true :=
  Tree.checkToFrom_split_eq box23791_11_gram37_run box23791_11_gram37_left_eq box23791_11_gram37_right_eq box23791_11_gram38_checked box23791_11_gram45_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
