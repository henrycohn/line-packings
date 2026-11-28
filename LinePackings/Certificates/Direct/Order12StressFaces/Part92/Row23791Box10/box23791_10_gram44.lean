module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box10.Bounds

/-! # Gram checks for row 23791 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box23791_10_gram44_run : box23791_10_gram32_right.bind (run row23791Orientation.signs 0 0x0) = box23791_10_gram32_right :=
  run_from_zero row23791Orientation.signs 0 box23791_10_gram32_right

private def box23791_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_10_gram32_right 0 0 1 2 (85376183153041) false).map Grid.toRows)
private def box23791_10_gram44_left : Option (Grid 12) := box23791_10_gram44_leftRows.map Grid.ofRows
private theorem box23791_10_gram44_left_eq : splitChild? row23791Orientation.signs box23791_10_gram32_right 0 0 1 2 (85376183153041) false = box23791_10_gram44_left := by decide +kernel

private def box23791_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_10_gram32_right 0 0 1 2 (85376183153041) true).map Grid.toRows)
private def box23791_10_gram44_right : Option (Grid 12) := box23791_10_gram44_rightRows.map Grid.ofRows
private theorem box23791_10_gram44_right_eq : splitChild? row23791Orientation.signs box23791_10_gram32_right 0 0 1 2 (85376183153041) true = box23791_10_gram44_right := by decide +kernel

private def box23791_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram44_left.bind (run row23791Orientation.signs 13 0xb28761528132826121603210605250212160b184602161204210))).map Grid.toRows)
private def box23791_10_gram45_run0 : Option (Grid 12) := box23791_10_gram45_run0Rows.map Grid.ofRows
private theorem box23791_10_gram45_run0_eq : (box23791_10_gram44_left.bind (run row23791Orientation.signs 13 0xb28761528132826121603210605250212160b184602161204210)) = box23791_10_gram45_run0 := by decide +kernel

private theorem box23791_10_gram45_run : box23791_10_gram44_left.bind (run row23791Orientation.signs 13 0xb28761528132826121603210605250212160b184602161204210) = box23791_10_gram45_run0 :=
  box23791_10_gram45_run0_eq

private def box23791_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_10_gram45_run0 0 0 0 7 (186710679230573) false).map Grid.toRows)
private def box23791_10_gram45_left : Option (Grid 12) := box23791_10_gram45_leftRows.map Grid.ofRows
private theorem box23791_10_gram45_left_eq : splitChild? row23791Orientation.signs box23791_10_gram45_run0 0 0 0 7 (186710679230573) false = box23791_10_gram45_left := by decide +kernel

private def box23791_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_10_gram45_run0 0 0 0 7 (186710679230573) true).map Grid.toRows)
private def box23791_10_gram45_right : Option (Grid 12) := box23791_10_gram45_rightRows.map Grid.ofRows
private theorem box23791_10_gram45_right_eq : splitChild? row23791Orientation.signs box23791_10_gram45_run0 0 0 0 7 (186710679230573) true = box23791_10_gram45_right := by decide +kernel

private def box23791_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram45_left.bind (run row23791Orientation.signs 2 0x81328261))).map Grid.toRows)
private def box23791_10_gram46_run0 : Option (Grid 12) := box23791_10_gram46_run0Rows.map Grid.ofRows
private theorem box23791_10_gram46_run0_eq : (box23791_10_gram45_left.bind (run row23791Orientation.signs 2 0x81328261)) = box23791_10_gram46_run0 := by decide +kernel

private theorem box23791_10_gram46_run : box23791_10_gram45_left.bind (run row23791Orientation.signs 2 0x81328261) = box23791_10_gram46_run0 :=
  box23791_10_gram46_run0_eq

private def box23791_10_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_10_gram46_run0 0 0 1 2 (72228467835444) false).map Grid.toRows)
private def box23791_10_gram46_left : Option (Grid 12) := box23791_10_gram46_leftRows.map Grid.ofRows
private theorem box23791_10_gram46_left_eq : splitChild? row23791Orientation.signs box23791_10_gram46_run0 0 0 1 2 (72228467835444) false = box23791_10_gram46_left := by decide +kernel

private def box23791_10_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_10_gram46_run0 0 0 1 2 (72228467835444) true).map Grid.toRows)
private def box23791_10_gram46_right : Option (Grid 12) := box23791_10_gram46_rightRows.map Grid.ofRows
private theorem box23791_10_gram46_right_eq : splitChild? row23791Orientation.signs box23791_10_gram46_run0 0 0 1 2 (72228467835444) true = box23791_10_gram46_right := by decide +kernel

private def box23791_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram46_left.bind (run row23791Orientation.signs 28 0xb072b28182b7b287b087b18487b284b281324281b271876182617621802171602160b18481328261b0613251762184216021712061204210))).map Grid.toRows)
private def box23791_10_gram47_run0 : Option (Grid 12) := box23791_10_gram47_run0Rows.map Grid.ofRows
private theorem box23791_10_gram47_run0_eq : (box23791_10_gram46_left.bind (run row23791Orientation.signs 28 0xb072b28182b7b287b087b18487b284b281324281b271876182617621802171602160b18481328261b0613251762184216021712061204210)) = box23791_10_gram47_run0 := by decide +kernel

private theorem box23791_10_gram47_run : box23791_10_gram46_left.bind (run row23791Orientation.signs 28 0xb072b28182b7b287b087b18487b284b281324281b271876182617621802171602160b18481328261b0613251762184216021712061204210) = box23791_10_gram47_run0 :=
  box23791_10_gram47_run0_eq

def box23791_10_gram47 : Tree 12 := .close 28 0xb072b28182b7b287b087b18487b284b281324281b271876182617621802171602160b18481328261b0613251762184216021712061204210
private theorem box23791_10_gram47_checked : box23791_10_gram47.checkToFrom row23791Orientation.signs (fun _ => false) box23791_10_gram46_left = true :=
  Tree.checkToFrom_close_eq box23791_10_gram47_run (by decide +kernel)

private def box23791_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram46_right.bind (run row23791Orientation.signs 32 0x64a7a69797a4975373829562753276816481746194319231762173216490946074a994a771b497a4b184975387b284b243b2b3827382b18295629162753281327681948174816481428187618261406194319231903142b791869283b27387b284b243b2b38273829162813264b1b681648142818261923142b79186b1849283b27387b284b2b382b1829162813284b18261923176217321716091869283b273b382b1829162813282619283b27398639253b38263526152605281324281b2718261762173215321502171203210))).map Grid.toRows)
private def box23791_10_gram48_run0 : Option (Grid 12) := box23791_10_gram48_run0Rows.map Grid.ofRows
private theorem box23791_10_gram48_run0_eq : (box23791_10_gram46_right.bind (run row23791Orientation.signs 32 0x64a7a69797a4975373829562753276816481746194319231762173216490946074a994a771b497a4b184975387b284b243b2b3827382b18295629162753281327681948174816481428187618261406194319231903142b791869283b27387b284b243b2b38273829162813264b1b681648142818261923142b79186b1849283b27387b284b2b382b1829162813284b18261923176217321716091869283b273b382b1829162813282619283b27398639253b38263526152605281324281b2718261762173215321502171203210)) = box23791_10_gram48_run0 := by decide +kernel

private def box23791_10_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram48_run0.bind (run row23791Orientation.signs 32 0x64a7a69797a4975373829562753276816481746194319231762173216490946074a994a771b497a4b184975387b284b243b2b3827382b18295629162753281327681948174816481428187618261406194319231903142b791869283b27387b284b243b2b38273829162813264b1b681648142818261923142b79186b1849283b27387b284b2b382b18291628132))).map Grid.toRows)
private def box23791_10_gram48_run32 : Option (Grid 12) := box23791_10_gram48_run32Rows.map Grid.ofRows
private theorem box23791_10_gram48_run32_eq : (box23791_10_gram48_run0.bind (run row23791Orientation.signs 32 0x64a7a69797a4975373829562753276816481746194319231762173216490946074a994a771b497a4b184975387b284b243b2b3827382b18295629162753281327681948174816481428187618261406194319231903142b791869283b27387b284b243b2b38273829162813264b1b681648142818261923142b79186b1849283b27387b284b2b382b18291628132)) = box23791_10_gram48_run32 := by decide +kernel

private def box23791_10_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram48_run32.bind (run row23791Orientation.signs 32 0x64a7a69797a4975373829562753276816481746194319231762173216490946074a994a771b497a4b184975387b284b243b2b3827382b18295629162753281327681948174816481428187618261))).map Grid.toRows)
private def box23791_10_gram48_run64 : Option (Grid 12) := box23791_10_gram48_run64Rows.map Grid.ofRows
private theorem box23791_10_gram48_run64_eq : (box23791_10_gram48_run32.bind (run row23791Orientation.signs 32 0x64a7a69797a4975373829562753276816481746194319231762173216490946074a994a771b497a4b184975387b284b243b2b3827382b18295629162753281327681948174816481428187618261)) = box23791_10_gram48_run64 := by decide +kernel

private def box23791_10_gram48_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram48_run64.bind (run row23791Orientation.signs 7 0x64a7a69797a49753738295627532))).map Grid.toRows)
private def box23791_10_gram48_run96 : Option (Grid 12) := box23791_10_gram48_run96Rows.map Grid.ofRows
private theorem box23791_10_gram48_run96_eq : (box23791_10_gram48_run64.bind (run row23791Orientation.signs 7 0x64a7a69797a49753738295627532)) = box23791_10_gram48_run96 := by decide +kernel

private theorem box23791_10_gram48_run : box23791_10_gram46_right.bind (run row23791Orientation.signs 103 0x64a7a69797a4975373829562753276816481746194319231762173216490946074a994a771b497a4b184975387b284b243b2b3827382b18295629162753281327681948174816481428187618261406194319231903142b791869283b27387b284b243b2b38273829162813264b1b681648142818261923142b79186b1849283b27387b284b2b382b1829162813284b18261923176217321716091869283b273b382b1829162813282619283b27398639253b38263526152605281324281b2718261762173215321502171203210) = box23791_10_gram48_run96 :=
  run_from_eq row23791Orientation.signs 32 71 0x64a7a69797a4975373829562753276816481746194319231762173216490946074a994a771b497a4b184975387b284b243b2b3827382b18295629162753281327681948174816481428187618261406194319231903142b791869283b27387b284b243b2b38273829162813264b1b681648142818261923142b79186b1849283b27387b284b2b382b1829162813284b18261923176217321716091869283b273b382b1829162813282619283b27398639253b38263526152605281324281b2718261762173215321502171203210 box23791_10_gram48_run0_eq (run_from_eq row23791Orientation.signs 32 39 0x64a7a69797a4975373829562753276816481746194319231762173216490946074a994a771b497a4b184975387b284b243b2b3827382b18295629162753281327681948174816481428187618261406194319231903142b791869283b27387b284b243b2b38273829162813264b1b681648142818261923142b79186b1849283b27387b284b2b382b18291628132 box23791_10_gram48_run32_eq (run_from_eq row23791Orientation.signs 32 7 0x64a7a69797a4975373829562753276816481746194319231762173216490946074a994a771b497a4b184975387b284b243b2b3827382b18295629162753281327681948174816481428187618261 box23791_10_gram48_run64_eq (box23791_10_gram48_run96_eq)))

def box23791_10_gram48 : Tree 12 := .close 103 0x64a7a69797a4975373829562753276816481746194319231762173216490946074a994a771b497a4b184975387b284b243b2b3827382b18295629162753281327681948174816481428187618261406194319231903142b791869283b27387b284b243b2b38273829162813264b1b681648142818261923142b79186b1849283b27387b284b2b382b1829162813284b18261923176217321716091869283b273b382b1829162813282619283b27398639253b38263526152605281324281b2718261762173215321502171203210
private theorem box23791_10_gram48_checked : box23791_10_gram48.checkToFrom row23791Orientation.signs (fun _ => false) box23791_10_gram46_right = true :=
  Tree.checkToFrom_close_eq box23791_10_gram48_run (by decide +kernel)

def box23791_10_gram46 : Tree 12 := .split 2 0x81328261 1 2 (72228467835444) box23791_10_gram47 box23791_10_gram48
private theorem box23791_10_gram46_checked : box23791_10_gram46.checkToFrom row23791Orientation.signs (fun _ => false) box23791_10_gram45_left = true :=
  Tree.checkToFrom_split_eq box23791_10_gram46_run box23791_10_gram46_left_eq box23791_10_gram46_right_eq box23791_10_gram47_checked box23791_10_gram48_checked

private def box23791_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram45_right.bind (run row23791Orientation.signs 16 0xb287617587b287617160b2878132876182617621617581327160826176217120))).map Grid.toRows)
private def box23791_10_gram49_run0 : Option (Grid 12) := box23791_10_gram49_run0Rows.map Grid.ofRows
private theorem box23791_10_gram49_run0_eq : (box23791_10_gram45_right.bind (run row23791Orientation.signs 16 0xb287617587b287617160b2878132876182617621617581327160826176217120)) = box23791_10_gram49_run0 := by decide +kernel

private theorem box23791_10_gram49_run : box23791_10_gram45_right.bind (run row23791Orientation.signs 16 0xb287617587b287617160b2878132876182617621617581327160826176217120) = box23791_10_gram49_run0 :=
  box23791_10_gram49_run0_eq

private def box23791_10_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_10_gram49_run0 0 0 1 2 (72228467835444) false).map Grid.toRows)
private def box23791_10_gram49_left : Option (Grid 12) := box23791_10_gram49_leftRows.map Grid.ofRows
private theorem box23791_10_gram49_left_eq : splitChild? row23791Orientation.signs box23791_10_gram49_run0 0 0 1 2 (72228467835444) false = box23791_10_gram49_left := by decide +kernel

private def box23791_10_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_10_gram49_run0 0 0 1 2 (72228467835444) true).map Grid.toRows)
private def box23791_10_gram49_right : Option (Grid 12) := box23791_10_gram49_rightRows.map Grid.ofRows
private theorem box23791_10_gram49_right_eq : splitChild? row23791Orientation.signs box23791_10_gram49_run0 0 0 1 2 (72228467835444) true = box23791_10_gram49_right := by decide +kernel

private def box23791_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram49_left.bind (run row23791Orientation.signs 8 0x32b7b283b382b3728261325173216120))).map Grid.toRows)
private def box23791_10_gram50_run0 : Option (Grid 12) := box23791_10_gram50_run0Rows.map Grid.ofRows
private theorem box23791_10_gram50_run0_eq : (box23791_10_gram49_left.bind (run row23791Orientation.signs 8 0x32b7b283b382b3728261325173216120)) = box23791_10_gram50_run0 := by decide +kernel

private theorem box23791_10_gram50_run : box23791_10_gram49_left.bind (run row23791Orientation.signs 8 0x32b7b283b382b3728261325173216120) = box23791_10_gram50_run0 :=
  box23791_10_gram50_run0_eq

def box23791_10_gram50 : Tree 12 := .close 8 0x32b7b283b382b3728261325173216120
private theorem box23791_10_gram50_checked : box23791_10_gram50.checkToFrom row23791Orientation.signs (fun _ => false) box23791_10_gram49_left = true :=
  Tree.checkToFrom_close_eq box23791_10_gram50_run (by decide +kernel)

private def box23791_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram49_right.bind (run row23791Orientation.signs 28 0x32b7b283b3827382b3727321716082b7b27387b2b382b37287618261762173217160b273b382b37261526052813282617621732150213210))).map Grid.toRows)
private def box23791_10_gram51_run0 : Option (Grid 12) := box23791_10_gram51_run0Rows.map Grid.ofRows
private theorem box23791_10_gram51_run0_eq : (box23791_10_gram49_right.bind (run row23791Orientation.signs 28 0x32b7b283b3827382b3727321716082b7b27387b2b382b37287618261762173217160b273b382b37261526052813282617621732150213210)) = box23791_10_gram51_run0 := by decide +kernel

private theorem box23791_10_gram51_run : box23791_10_gram49_right.bind (run row23791Orientation.signs 28 0x32b7b283b3827382b3727321716082b7b27387b2b382b37287618261762173217160b273b382b37261526052813282617621732150213210) = box23791_10_gram51_run0 :=
  box23791_10_gram51_run0_eq

def box23791_10_gram51 : Tree 12 := .close 28 0x32b7b283b3827382b3727321716082b7b27387b2b382b37287618261762173217160b273b382b37261526052813282617621732150213210
private theorem box23791_10_gram51_checked : box23791_10_gram51.checkToFrom row23791Orientation.signs (fun _ => false) box23791_10_gram49_right = true :=
  Tree.checkToFrom_close_eq box23791_10_gram51_run (by decide +kernel)

def box23791_10_gram49 : Tree 12 := .split 16 0xb287617587b287617160b2878132876182617621617581327160826176217120 1 2 (72228467835444) box23791_10_gram50 box23791_10_gram51
private theorem box23791_10_gram49_checked : box23791_10_gram49.checkToFrom row23791Orientation.signs (fun _ => false) box23791_10_gram45_right = true :=
  Tree.checkToFrom_split_eq box23791_10_gram49_run box23791_10_gram49_left_eq box23791_10_gram49_right_eq box23791_10_gram50_checked box23791_10_gram51_checked

def box23791_10_gram45 : Tree 12 := .split 13 0xb28761528132826121603210605250212160b184602161204210 0 7 (186710679230573) box23791_10_gram46 box23791_10_gram49
private theorem box23791_10_gram45_checked : box23791_10_gram45.checkToFrom row23791Orientation.signs (fun _ => false) box23791_10_gram44_left = true :=
  Tree.checkToFrom_split_eq box23791_10_gram45_run box23791_10_gram45_left_eq box23791_10_gram45_right_eq box23791_10_gram46_checked box23791_10_gram49_checked

private def box23791_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram44_right.bind (run row23791Orientation.signs 32 0xb273b3824251b273b382843254814281826180614251b273b382853281328261732171203210b2739863b382635261526052813280328261732153215021213071203210b273b382b273b38281325481856182617321213071203210b273b382615281328261732121307120321061528132826121303210b2876152873281328761826173212130712032106152213073203210))).map Grid.toRows)
private def box23791_10_gram52_run0 : Option (Grid 12) := box23791_10_gram52_run0Rows.map Grid.ofRows
private theorem box23791_10_gram52_run0_eq : (box23791_10_gram44_right.bind (run row23791Orientation.signs 32 0xb273b3824251b273b382843254814281826180614251b273b382853281328261732171203210b2739863b382635261526052813280328261732153215021213071203210b273b382b273b38281325481856182617321213071203210b273b382615281328261732121307120321061528132826121303210b2876152873281328761826173212130712032106152213073203210)) = box23791_10_gram52_run0 := by decide +kernel

private def box23791_10_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram52_run0.bind (run row23791Orientation.signs 32 0xb273b3824251b273b382843254814281826180614251b273b382853281328261732171203210b2739863b382635261526052813280328261732153215021213071203210b273b382b273b3828132548185618261))).map Grid.toRows)
private def box23791_10_gram52_run32 : Option (Grid 12) := box23791_10_gram52_run32Rows.map Grid.ofRows
private theorem box23791_10_gram52_run32_eq : (box23791_10_gram52_run0.bind (run row23791Orientation.signs 32 0xb273b3824251b273b382843254814281826180614251b273b382853281328261732171203210b2739863b382635261526052813280328261732153215021213071203210b273b382b273b3828132548185618261)) = box23791_10_gram52_run32 := by decide +kernel

private def box23791_10_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram52_run32.bind (run row23791Orientation.signs 10 0xb273b3824251b273b38284325481428182618061))).map Grid.toRows)
private def box23791_10_gram52_run64 : Option (Grid 12) := box23791_10_gram52_run64Rows.map Grid.ofRows
private theorem box23791_10_gram52_run64_eq : (box23791_10_gram52_run32.bind (run row23791Orientation.signs 10 0xb273b3824251b273b38284325481428182618061)) = box23791_10_gram52_run64 := by decide +kernel

private theorem box23791_10_gram52_run : box23791_10_gram44_right.bind (run row23791Orientation.signs 74 0xb273b3824251b273b382843254814281826180614251b273b382853281328261732171203210b2739863b382635261526052813280328261732153215021213071203210b273b382b273b38281325481856182617321213071203210b273b382615281328261732121307120321061528132826121303210b2876152873281328761826173212130712032106152213073203210) = box23791_10_gram52_run64 :=
  run_from_eq row23791Orientation.signs 32 42 0xb273b3824251b273b382843254814281826180614251b273b382853281328261732171203210b2739863b382635261526052813280328261732153215021213071203210b273b382b273b38281325481856182617321213071203210b273b382615281328261732121307120321061528132826121303210b2876152873281328761826173212130712032106152213073203210 box23791_10_gram52_run0_eq (run_from_eq row23791Orientation.signs 32 10 0xb273b3824251b273b382843254814281826180614251b273b382853281328261732171203210b2739863b382635261526052813280328261732153215021213071203210b273b382b273b3828132548185618261 box23791_10_gram52_run32_eq (box23791_10_gram52_run64_eq))

private def box23791_10_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_10_gram52_run64 0 0 0 7 (186710679230573) false).map Grid.toRows)
private def box23791_10_gram52_left : Option (Grid 12) := box23791_10_gram52_leftRows.map Grid.ofRows
private theorem box23791_10_gram52_left_eq : splitChild? row23791Orientation.signs box23791_10_gram52_run64 0 0 0 7 (186710679230573) false = box23791_10_gram52_left := by decide +kernel

private def box23791_10_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_10_gram52_run64 0 0 0 7 (186710679230573) true).map Grid.toRows)
private def box23791_10_gram52_right : Option (Grid 12) := box23791_10_gram52_rightRows.map Grid.ofRows
private theorem box23791_10_gram52_right_eq : splitChild? row23791Orientation.signs box23791_10_gram52_run64 0 0 0 7 (186710679230573) true = box23791_10_gram52_right := by decide +kernel

private def box23791_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram52_left.bind (run row23791Orientation.signs 32 0x94a797a497837382746164909460984074a994a797a464817461406164909760946074a994a797a487b284b2768174816481428140616490946094a797a4b27387b284b2b3827382873274816481428140619460b27387b284b2b3827382648142814061b27387b284b2b38264814281b27384b2b3824281b27384b2b3829760b273b3828732762173217120))).map Grid.toRows)
private def box23791_10_gram53_run0 : Option (Grid 12) := box23791_10_gram53_run0Rows.map Grid.ofRows
private theorem box23791_10_gram53_run0_eq : (box23791_10_gram52_left.bind (run row23791Orientation.signs 32 0x94a797a497837382746164909460984074a994a797a464817461406164909760946074a994a797a487b284b2768174816481428140616490946094a797a4b27387b284b2b3827382873274816481428140619460b27387b284b2b3827382648142814061b27387b284b2b38264814281b27384b2b3824281b27384b2b3829760b273b3828732762173217120)) = box23791_10_gram53_run0 := by decide +kernel

private def box23791_10_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram53_run0.bind (run row23791Orientation.signs 32 0x94a797a497837382746164909460984074a994a797a464817461406164909760946074a994a797a487b284b2768174816481428140616490946094a797a4b27387b284b2b382738287327481))).map Grid.toRows)
private def box23791_10_gram53_run32 : Option (Grid 12) := box23791_10_gram53_run32Rows.map Grid.ofRows
private theorem box23791_10_gram53_run32_eq : (box23791_10_gram53_run0.bind (run row23791Orientation.signs 32 0x94a797a497837382746164909460984074a994a797a464817461406164909760946074a994a797a487b284b2768174816481428140616490946094a797a4b27387b284b2b382738287327481)) = box23791_10_gram53_run32 := by decide +kernel

private def box23791_10_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram53_run32.bind (run row23791Orientation.signs 6 0x94a797a49783738274616490))).map Grid.toRows)
private def box23791_10_gram53_run64 : Option (Grid 12) := box23791_10_gram53_run64Rows.map Grid.ofRows
private theorem box23791_10_gram53_run64_eq : (box23791_10_gram53_run32.bind (run row23791Orientation.signs 6 0x94a797a49783738274616490)) = box23791_10_gram53_run64 := by decide +kernel

private theorem box23791_10_gram53_run : box23791_10_gram52_left.bind (run row23791Orientation.signs 70 0x94a797a497837382746164909460984074a994a797a464817461406164909760946074a994a797a487b284b2768174816481428140616490946094a797a4b27387b284b2b3827382873274816481428140619460b27387b284b2b3827382648142814061b27387b284b2b38264814281b27384b2b3824281b27384b2b3829760b273b3828732762173217120) = box23791_10_gram53_run64 :=
  run_from_eq row23791Orientation.signs 32 38 0x94a797a497837382746164909460984074a994a797a464817461406164909760946074a994a797a487b284b2768174816481428140616490946094a797a4b27387b284b2b3827382873274816481428140619460b27387b284b2b3827382648142814061b27387b284b2b38264814281b27384b2b3824281b27384b2b3829760b273b3828732762173217120 box23791_10_gram53_run0_eq (run_from_eq row23791Orientation.signs 32 6 0x94a797a497837382746164909460984074a994a797a464817461406164909760946074a994a797a487b284b2768174816481428140616490946094a797a4b27387b284b2b382738287327481 box23791_10_gram53_run32_eq (box23791_10_gram53_run64_eq))

def box23791_10_gram53 : Tree 12 := .close 70 0x94a797a497837382746164909460984074a994a797a464817461406164909760946074a994a797a487b284b2768174816481428140616490946094a797a4b27387b284b2b3827382873274816481428140619460b27387b284b2b3827382648142814061b27387b284b2b38264814281b27384b2b3824281b27384b2b3829760b273b3828732762173217120
private theorem box23791_10_gram53_checked : box23791_10_gram53.checkToFrom row23791Orientation.signs (fun _ => false) box23791_10_gram52_left = true :=
  Tree.checkToFrom_close_eq box23791_10_gram53_run (by decide +kernel)

private def box23791_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram52_right.bind (run row23791Orientation.signs 32 0x312032b7b382b273b3827382b372b27387b2b3827382b372b27387b2b3827382b372b27387b2b3827382b372b27387b2b3827382b372b27387b2b382b372b273b382b372b273b382b3727320))).map Grid.toRows)
private def box23791_10_gram54_run0 : Option (Grid 12) := box23791_10_gram54_run0Rows.map Grid.ofRows
private theorem box23791_10_gram54_run0_eq : (box23791_10_gram52_right.bind (run row23791Orientation.signs 32 0x312032b7b382b273b3827382b372b27387b2b3827382b372b27387b2b3827382b372b27387b2b3827382b372b27387b2b3827382b372b27387b2b382b372b273b382b372b273b382b3727320)) = box23791_10_gram54_run0 := by decide +kernel

private def box23791_10_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram54_run0.bind (run row23791Orientation.signs 6 0x312032b7b382b273b3827382))).map Grid.toRows)
private def box23791_10_gram54_run32 : Option (Grid 12) := box23791_10_gram54_run32Rows.map Grid.ofRows
private theorem box23791_10_gram54_run32_eq : (box23791_10_gram54_run0.bind (run row23791Orientation.signs 6 0x312032b7b382b273b3827382)) = box23791_10_gram54_run32 := by decide +kernel

private theorem box23791_10_gram54_run : box23791_10_gram52_right.bind (run row23791Orientation.signs 38 0x312032b7b382b273b3827382b372b27387b2b3827382b372b27387b2b3827382b372b27387b2b3827382b372b27387b2b3827382b372b27387b2b382b372b273b382b372b273b382b3727320) = box23791_10_gram54_run32 :=
  run_from_eq row23791Orientation.signs 32 6 0x312032b7b382b273b3827382b372b27387b2b3827382b372b27387b2b3827382b372b27387b2b3827382b372b27387b2b3827382b372b27387b2b382b372b273b382b372b273b382b3727320 box23791_10_gram54_run0_eq (box23791_10_gram54_run32_eq)

def box23791_10_gram54 : Tree 12 := .close 38 0x312032b7b382b273b3827382b372b27387b2b3827382b372b27387b2b3827382b372b27387b2b3827382b372b27387b2b3827382b372b27387b2b382b372b273b382b372b273b382b3727320
private theorem box23791_10_gram54_checked : box23791_10_gram54.checkToFrom row23791Orientation.signs (fun _ => false) box23791_10_gram52_right = true :=
  Tree.checkToFrom_close_eq box23791_10_gram54_run (by decide +kernel)

def box23791_10_gram52 : Tree 12 := .split 74 0xb273b3824251b273b382843254814281826180614251b273b382853281328261732171203210b2739863b382635261526052813280328261732153215021213071203210b273b382b273b38281325481856182617321213071203210b273b382615281328261732121307120321061528132826121303210b2876152873281328761826173212130712032106152213073203210 0 7 (186710679230573) box23791_10_gram53 box23791_10_gram54
private theorem box23791_10_gram52_checked : box23791_10_gram52.checkToFrom row23791Orientation.signs (fun _ => false) box23791_10_gram44_right = true :=
  Tree.checkToFrom_split_eq box23791_10_gram52_run box23791_10_gram52_left_eq box23791_10_gram52_right_eq box23791_10_gram53_checked box23791_10_gram54_checked

def box23791_10_gram44 : Tree 12 := .split 0 0x0 1 2 (85376183153041) box23791_10_gram45 box23791_10_gram52
theorem box23791_10_gram44_checked : box23791_10_gram44.checkToFrom row23791Orientation.signs (fun _ => false) box23791_10_gram32_right = true :=
  Tree.checkToFrom_split_eq box23791_10_gram44_run box23791_10_gram44_left_eq box23791_10_gram44_right_eq box23791_10_gram45_checked box23791_10_gram52_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
