module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box13.Bounds

/-! # Gram checks for row 30498 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram77_left.bind (run row30498Orientation.signs 8 0x54717120215070a250a2a082b7a582a5))).map Grid.toRows)
private def box30498_13_gram78_run0 : Option (Grid 12) := box30498_13_gram78_run0Rows.map Grid.ofRows
private theorem box30498_13_gram78_run0_eq : (box30498_13_gram77_left.bind (run row30498Orientation.signs 8 0x54717120215070a250a2a082b7a582a5)) = box30498_13_gram78_run0 := by decide +kernel

private theorem box30498_13_gram78_run : box30498_13_gram77_left.bind (run row30498Orientation.signs 8 0x54717120215070a250a2a082b7a582a5) = box30498_13_gram78_run0 :=
  box30498_13_gram78_run0_eq

private def box30498_13_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram78_run0 0 0 2 10 (-87857717546406) false).map Grid.toRows)
private def box30498_13_gram78_left : Option (Grid 12) := box30498_13_gram78_leftRows.map Grid.ofRows
private theorem box30498_13_gram78_left_eq : splitChild? row30498Orientation.signs box30498_13_gram78_run0 0 0 2 10 (-87857717546406) false = box30498_13_gram78_left := by decide +kernel

private def box30498_13_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram78_run0 0 0 2 10 (-87857717546406) true).map Grid.toRows)
private def box30498_13_gram78_right : Option (Grid 12) := box30498_13_gram78_rightRows.map Grid.ofRows
private theorem box30498_13_gram78_right_eq : splitChild? row30498Orientation.signs box30498_13_gram78_run0 0 0 2 10 (-87857717546406) true = box30498_13_gram78_right := by decide +kernel

private def box30498_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram78_left.bind (run row30498Orientation.signs 32 0x92a7549774a521a59175a19454717120549774a521a59175a19454717120549774a521a59175a1945471712021a59175a19471205497a975a17591752150712095b770a250a2a082b76242a6b2a582a56475b26576a275a265a2))).map Grid.toRows)
private def box30498_13_gram79_run0 : Option (Grid 12) := box30498_13_gram79_run0Rows.map Grid.ofRows
private theorem box30498_13_gram79_run0_eq : (box30498_13_gram78_left.bind (run row30498Orientation.signs 32 0x92a7549774a521a59175a19454717120549774a521a59175a19454717120549774a521a59175a1945471712021a59175a19471205497a975a17591752150712095b770a250a2a082b76242a6b2a582a56475b26576a275a265a2)) = box30498_13_gram79_run0 := by decide +kernel

private def box30498_13_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram79_run0.bind (run row30498Orientation.signs 13 0x92a7549774a521a59175a19454717120549774a521a59175a194))).map Grid.toRows)
private def box30498_13_gram79_run32 : Option (Grid 12) := box30498_13_gram79_run32Rows.map Grid.ofRows
private theorem box30498_13_gram79_run32_eq : (box30498_13_gram79_run0.bind (run row30498Orientation.signs 13 0x92a7549774a521a59175a19454717120549774a521a59175a194)) = box30498_13_gram79_run32 := by decide +kernel

private theorem box30498_13_gram79_run : box30498_13_gram78_left.bind (run row30498Orientation.signs 45 0x92a7549774a521a59175a19454717120549774a521a59175a19454717120549774a521a59175a1945471712021a59175a19471205497a975a17591752150712095b770a250a2a082b76242a6b2a582a56475b26576a275a265a2) = box30498_13_gram79_run32 :=
  run_from_eq row30498Orientation.signs 32 13 0x92a7549774a521a59175a19454717120549774a521a59175a19454717120549774a521a59175a1945471712021a59175a19471205497a975a17591752150712095b770a250a2a082b76242a6b2a582a56475b26576a275a265a2 box30498_13_gram79_run0_eq (box30498_13_gram79_run32_eq)

private def box30498_13_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram79_run32 0 0 5 10 (84032199868561) false).map Grid.toRows)
private def box30498_13_gram79_left : Option (Grid 12) := box30498_13_gram79_leftRows.map Grid.ofRows
private theorem box30498_13_gram79_left_eq : splitChild? row30498Orientation.signs box30498_13_gram79_run32 0 0 5 10 (84032199868561) false = box30498_13_gram79_left := by decide +kernel

private def box30498_13_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram79_run32 0 0 5 10 (84032199868561) true).map Grid.toRows)
private def box30498_13_gram79_right : Option (Grid 12) := box30498_13_gram79_rightRows.map Grid.ofRows
private theorem box30498_13_gram79_right_eq : splitChild? row30498Orientation.signs box30498_13_gram79_run32 0 0 5 10 (84032199868561) true = box30498_13_gram79_right := by decide +kernel

private def box30498_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram79_left.bind (run row30498Orientation.signs 32 0xa69797a696b5a97596759574a9549783984295715471712095b792a7549797a584a574a592a542a571a521a5a175a1b491a4a95470a2a082b7625471712095b754b7b497b7a587a574a582a521a5ba75a975b475b175a175b765b265a19475a265a254717120))).map Grid.toRows)
private def box30498_13_gram80_run0 : Option (Grid 12) := box30498_13_gram80_run0Rows.map Grid.ofRows
private theorem box30498_13_gram80_run0_eq : (box30498_13_gram79_left.bind (run row30498Orientation.signs 32 0xa69797a696b5a97596759574a9549783984295715471712095b792a7549797a584a574a592a542a571a521a5a175a1b491a4a95470a2a082b7625471712095b754b7b497b7a587a574a582a521a5ba75a975b475b175a175b765b265a19475a265a254717120)) = box30498_13_gram80_run0 := by decide +kernel

private def box30498_13_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram80_run0.bind (run row30498Orientation.signs 19 0xa69797a696b5a97596759574a9549783984295715471712095b792a7549797a584a574a592a5))).map Grid.toRows)
private def box30498_13_gram80_run32 : Option (Grid 12) := box30498_13_gram80_run32Rows.map Grid.ofRows
private theorem box30498_13_gram80_run32_eq : (box30498_13_gram80_run0.bind (run row30498Orientation.signs 19 0xa69797a696b5a97596759574a9549783984295715471712095b792a7549797a584a574a592a5)) = box30498_13_gram80_run32 := by decide +kernel

private theorem box30498_13_gram80_run : box30498_13_gram79_left.bind (run row30498Orientation.signs 51 0xa69797a696b5a97596759574a9549783984295715471712095b792a7549797a584a574a592a542a571a521a5a175a1b491a4a95470a2a082b7625471712095b754b7b497b7a587a574a582a521a5ba75a975b475b175a175b765b265a19475a265a254717120) = box30498_13_gram80_run32 :=
  run_from_eq row30498Orientation.signs 32 19 0xa69797a696b5a97596759574a9549783984295715471712095b792a7549797a584a574a592a542a571a521a5a175a1b491a4a95470a2a082b7625471712095b754b7b497b7a587a574a582a521a5ba75a975b475b175a175b765b265a19475a265a254717120 box30498_13_gram80_run0_eq (box30498_13_gram80_run32_eq)

def box30498_13_gram80 : Tree 12 := .close 51 0xa69797a696b5a97596759574a9549783984295715471712095b792a7549797a584a574a592a542a571a521a5a175a1b491a4a95470a2a082b7625471712095b754b7b497b7a587a574a582a521a5ba75a975b475b175a175b765b265a19475a265a254717120
private theorem box30498_13_gram80_checked : box30498_13_gram80.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram79_left = true :=
  Tree.checkToFrom_close_eq box30498_13_gram80_run (by decide +kernel)

private def box30498_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram79_right.bind (run row30498Orientation.signs 32 0x71a57195a1b491b491749754978398425471712095b792a7b49797a584a574a592a542a521a5b475b175a1759574a954978370a2a08298425471712092ba95b792a7549784a574a592a542a571a521a5ba75a975a175a1b4a194a954807370a2a082ba62b762b4715471712095b7b4975497b7a587a574a5b2a582a521a5a975b175a175b765b26575a265a2))).map Grid.toRows)
private def box30498_13_gram81_run0 : Option (Grid 12) := box30498_13_gram81_run0Rows.map Grid.ofRows
private theorem box30498_13_gram81_run0_eq : (box30498_13_gram79_right.bind (run row30498Orientation.signs 32 0x71a57195a1b491b491749754978398425471712095b792a7b49797a584a574a592a542a521a5b475b175a1759574a954978370a2a08298425471712092ba95b792a7549784a574a592a542a571a521a5ba75a975a175a1b4a194a954807370a2a082ba62b762b4715471712095b7b4975497b7a587a574a5b2a582a521a5a975b175a175b765b26575a265a2)) = box30498_13_gram81_run0 := by decide +kernel

private def box30498_13_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram81_run0.bind (run row30498Orientation.signs 32 0x71a57195a1b491b491749754978398425471712095b792a7b49797a584a574a592a542a521a5b475b175a1759574a954978370a2a08298425471712092ba95b792a7549784a574a592a542a5))).map Grid.toRows)
private def box30498_13_gram81_run32 : Option (Grid 12) := box30498_13_gram81_run32Rows.map Grid.ofRows
private theorem box30498_13_gram81_run32_eq : (box30498_13_gram81_run0.bind (run row30498Orientation.signs 32 0x71a57195a1b491b491749754978398425471712095b792a7b49797a584a574a592a542a521a5b475b175a1759574a954978370a2a08298425471712092ba95b792a7549784a574a592a542a5)) = box30498_13_gram81_run32 := by decide +kernel

private def box30498_13_gram81_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram81_run32.bind (run row30498Orientation.signs 6 0x71a57195a1b491b491749754))).map Grid.toRows)
private def box30498_13_gram81_run64 : Option (Grid 12) := box30498_13_gram81_run64Rows.map Grid.ofRows
private theorem box30498_13_gram81_run64_eq : (box30498_13_gram81_run32.bind (run row30498Orientation.signs 6 0x71a57195a1b491b491749754)) = box30498_13_gram81_run64 := by decide +kernel

private theorem box30498_13_gram81_run : box30498_13_gram79_right.bind (run row30498Orientation.signs 70 0x71a57195a1b491b491749754978398425471712095b792a7b49797a584a574a592a542a521a5b475b175a1759574a954978370a2a08298425471712092ba95b792a7549784a574a592a542a571a521a5ba75a975a175a1b4a194a954807370a2a082ba62b762b4715471712095b7b4975497b7a587a574a5b2a582a521a5a975b175a175b765b26575a265a2) = box30498_13_gram81_run64 :=
  run_from_eq row30498Orientation.signs 32 38 0x71a57195a1b491b491749754978398425471712095b792a7b49797a584a574a592a542a521a5b475b175a1759574a954978370a2a08298425471712092ba95b792a7549784a574a592a542a571a521a5ba75a975a175a1b4a194a954807370a2a082ba62b762b4715471712095b7b4975497b7a587a574a5b2a582a521a5a975b175a175b765b26575a265a2 box30498_13_gram81_run0_eq (run_from_eq row30498Orientation.signs 32 6 0x71a57195a1b491b491749754978398425471712095b792a7b49797a584a574a592a542a521a5b475b175a1759574a954978370a2a08298425471712092ba95b792a7549784a574a592a542a5 box30498_13_gram81_run32_eq (box30498_13_gram81_run64_eq))

def box30498_13_gram81 : Tree 12 := .close 70 0x71a57195a1b491b491749754978398425471712095b792a7b49797a584a574a592a542a521a5b475b175a1759574a954978370a2a08298425471712092ba95b792a7549784a574a592a542a571a521a5ba75a975a175a1b4a194a954807370a2a082ba62b762b4715471712095b7b4975497b7a587a574a5b2a582a521a5a975b175a175b765b26575a265a2
private theorem box30498_13_gram81_checked : box30498_13_gram81.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram79_right = true :=
  Tree.checkToFrom_close_eq box30498_13_gram81_run (by decide +kernel)

def box30498_13_gram79 : Tree 12 := .split 45 0x92a7549774a521a59175a19454717120549774a521a59175a19454717120549774a521a59175a1945471712021a59175a19471205497a975a17591752150712095b770a250a2a082b76242a6b2a582a56475b26576a275a265a2 5 10 (84032199868561) box30498_13_gram80 box30498_13_gram81
private theorem box30498_13_gram79_checked : box30498_13_gram79.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram78_left = true :=
  Tree.checkToFrom_split_eq box30498_13_gram79_run box30498_13_gram79_left_eq box30498_13_gram79_right_eq box30498_13_gram80_checked box30498_13_gram81_checked

private def box30498_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram78_right.bind (run row30498Orientation.signs 12 0x95b7b762215042a66475b26576a275a265a270a250a2a072))).map Grid.toRows)
private def box30498_13_gram82_run0 : Option (Grid 12) := box30498_13_gram82_run0Rows.map Grid.ofRows
private theorem box30498_13_gram82_run0_eq : (box30498_13_gram78_right.bind (run row30498Orientation.signs 12 0x95b7b762215042a66475b26576a275a265a270a250a2a072)) = box30498_13_gram82_run0 := by decide +kernel

private theorem box30498_13_gram82_run : box30498_13_gram78_right.bind (run row30498Orientation.signs 12 0x95b7b762215042a66475b26576a275a265a270a250a2a072) = box30498_13_gram82_run0 :=
  box30498_13_gram82_run0_eq

private def box30498_13_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram82_run0 0 0 5 10 (84032199868561) false).map Grid.toRows)
private def box30498_13_gram82_left : Option (Grid 12) := box30498_13_gram82_leftRows.map Grid.ofRows
private theorem box30498_13_gram82_left_eq : splitChild? row30498Orientation.signs box30498_13_gram82_run0 0 0 5 10 (84032199868561) false = box30498_13_gram82_left := by decide +kernel

private def box30498_13_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram82_run0 0 0 5 10 (84032199868561) true).map Grid.toRows)
private def box30498_13_gram82_right : Option (Grid 12) := box30498_13_gram82_rightRows.map Grid.ofRows
private theorem box30498_13_gram82_right_eq : splitChild? row30498Orientation.signs box30498_13_gram82_run0 0 0 5 10 (84032199868561) true = box30498_13_gram82_right := by decide +kernel

private def box30498_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram82_left.bind (run row30498Orientation.signs 28 0x218081a521a5a1948073a975a175917595b771a5a1b4a194ba62b762b49787a574a582a5a975b475b1759175b765b26575a265a254717120))).map Grid.toRows)
private def box30498_13_gram83_run0 : Option (Grid 12) := box30498_13_gram83_run0Rows.map Grid.ofRows
private theorem box30498_13_gram83_run0_eq : (box30498_13_gram82_left.bind (run row30498Orientation.signs 28 0x218081a521a5a1948073a975a175917595b771a5a1b4a194ba62b762b49787a574a582a5a975b475b1759175b765b26575a265a254717120)) = box30498_13_gram83_run0 := by decide +kernel

private theorem box30498_13_gram83_run : box30498_13_gram82_left.bind (run row30498Orientation.signs 28 0x218081a521a5a1948073a975a175917595b771a5a1b4a194ba62b762b49787a574a582a5a975b475b1759175b765b26575a265a254717120) = box30498_13_gram83_run0 :=
  box30498_13_gram83_run0_eq

def box30498_13_gram83 : Tree 12 := .close 28 0x218081a521a5a1948073a975a175917595b771a5a1b4a194ba62b762b49787a574a582a5a975b475b1759175b765b26575a265a254717120
private theorem box30498_13_gram83_checked : box30498_13_gram83.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram82_left = true :=
  Tree.checkToFrom_close_eq box30498_13_gram83_run (by decide +kernel)

private def box30498_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram82_right.bind (run row30498Orientation.signs 32 0xa69797a696b5a97596759574a954978398425471712095b792a7549797a584a574a592a542a571a521a5a185a1b49574a954978370a298425471a0518120712092ba92a7b497549784a574a592a542a571a521a5a185b175a1b49574a95470a25471a05181207120b497549774a571a521a5a185b175a1b4547181207120b497549774a571a521a5a175a1b480735471b497549774a571a5b475b175a1945471712095b7549774a521a5ba75a975a1759175a19470a250a2a082b762547195b75497b7a587a574a582a5a9759175b765b26575a265a254717120))).map Grid.toRows)
private def box30498_13_gram84_run0 : Option (Grid 12) := box30498_13_gram84_run0Rows.map Grid.ofRows
private theorem box30498_13_gram84_run0_eq : (box30498_13_gram82_right.bind (run row30498Orientation.signs 32 0xa69797a696b5a97596759574a954978398425471712095b792a7549797a584a574a592a542a571a521a5a185a1b49574a954978370a298425471a0518120712092ba92a7b497549784a574a592a542a571a521a5a185b175a1b49574a95470a25471a05181207120b497549774a571a521a5a185b175a1b4547181207120b497549774a571a521a5a175a1b480735471b497549774a571a5b475b175a1945471712095b7549774a521a5ba75a975a1759175a19470a250a2a082b762547195b75497b7a587a574a582a5a9759175b765b26575a265a254717120)) = box30498_13_gram84_run0 := by decide +kernel

private def box30498_13_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram84_run0.bind (run row30498Orientation.signs 32 0xa69797a696b5a97596759574a954978398425471712095b792a7549797a584a574a592a542a571a521a5a185a1b49574a954978370a298425471a0518120712092ba92a7b497549784a574a592a542a571a521a5a185b175a1b49574a95470a25471a05181207120b497549774a571a521a5a185b175a1b4547181207120b497549774a571a521a5a175a1b480735471b497549774a571a5b475))).map Grid.toRows)
private def box30498_13_gram84_run32 : Option (Grid 12) := box30498_13_gram84_run32Rows.map Grid.ofRows
private theorem box30498_13_gram84_run32_eq : (box30498_13_gram84_run0.bind (run row30498Orientation.signs 32 0xa69797a696b5a97596759574a954978398425471712095b792a7549797a584a574a592a542a571a521a5a185a1b49574a954978370a298425471a0518120712092ba92a7b497549784a574a592a542a571a521a5a185b175a1b49574a95470a25471a05181207120b497549774a571a521a5a185b175a1b4547181207120b497549774a571a521a5a175a1b480735471b497549774a571a5b475)) = box30498_13_gram84_run32 := by decide +kernel

private def box30498_13_gram84_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram84_run32.bind (run row30498Orientation.signs 32 0xa69797a696b5a97596759574a954978398425471712095b792a7549797a584a574a592a542a571a521a5a185a1b49574a954978370a298425471a0518120712092ba92a7b497549784a574a592a542a571a521a5a185b175a1b4))).map Grid.toRows)
private def box30498_13_gram84_run64 : Option (Grid 12) := box30498_13_gram84_run64Rows.map Grid.ofRows
private theorem box30498_13_gram84_run64_eq : (box30498_13_gram84_run32.bind (run row30498Orientation.signs 32 0xa69797a696b5a97596759574a954978398425471712095b792a7549797a584a574a592a542a571a521a5a185a1b49574a954978370a298425471a0518120712092ba92a7b497549784a574a592a542a571a521a5a185b175a1b4)) = box30498_13_gram84_run64 := by decide +kernel

private def box30498_13_gram84_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram84_run64.bind (run row30498Orientation.signs 13 0xa69797a696b5a97596759574a954978398425471712095b792a7))).map Grid.toRows)
private def box30498_13_gram84_run96 : Option (Grid 12) := box30498_13_gram84_run96Rows.map Grid.ofRows
private theorem box30498_13_gram84_run96_eq : (box30498_13_gram84_run64.bind (run row30498Orientation.signs 13 0xa69797a696b5a97596759574a954978398425471712095b792a7)) = box30498_13_gram84_run96 := by decide +kernel

private theorem box30498_13_gram84_run : box30498_13_gram82_right.bind (run row30498Orientation.signs 109 0xa69797a696b5a97596759574a954978398425471712095b792a7549797a584a574a592a542a571a521a5a185a1b49574a954978370a298425471a0518120712092ba92a7b497549784a574a592a542a571a521a5a185b175a1b49574a95470a25471a05181207120b497549774a571a521a5a185b175a1b4547181207120b497549774a571a521a5a175a1b480735471b497549774a571a5b475b175a1945471712095b7549774a521a5ba75a975a1759175a19470a250a2a082b762547195b75497b7a587a574a582a5a9759175b765b26575a265a254717120) = box30498_13_gram84_run96 :=
  run_from_eq row30498Orientation.signs 32 77 0xa69797a696b5a97596759574a954978398425471712095b792a7549797a584a574a592a542a571a521a5a185a1b49574a954978370a298425471a0518120712092ba92a7b497549784a574a592a542a571a521a5a185b175a1b49574a95470a25471a05181207120b497549774a571a521a5a185b175a1b4547181207120b497549774a571a521a5a175a1b480735471b497549774a571a5b475b175a1945471712095b7549774a521a5ba75a975a1759175a19470a250a2a082b762547195b75497b7a587a574a582a5a9759175b765b26575a265a254717120 box30498_13_gram84_run0_eq (run_from_eq row30498Orientation.signs 32 45 0xa69797a696b5a97596759574a954978398425471712095b792a7549797a584a574a592a542a571a521a5a185a1b49574a954978370a298425471a0518120712092ba92a7b497549784a574a592a542a571a521a5a185b175a1b49574a95470a25471a05181207120b497549774a571a521a5a185b175a1b4547181207120b497549774a571a521a5a175a1b480735471b497549774a571a5b475 box30498_13_gram84_run32_eq (run_from_eq row30498Orientation.signs 32 13 0xa69797a696b5a97596759574a954978398425471712095b792a7549797a584a574a592a542a571a521a5a185a1b49574a954978370a298425471a0518120712092ba92a7b497549784a574a592a542a571a521a5a185b175a1b4 box30498_13_gram84_run64_eq (box30498_13_gram84_run96_eq)))

def box30498_13_gram84 : Tree 12 := .close 109 0xa69797a696b5a97596759574a954978398425471712095b792a7549797a584a574a592a542a571a521a5a185a1b49574a954978370a298425471a0518120712092ba92a7b497549784a574a592a542a571a521a5a185b175a1b49574a95470a25471a05181207120b497549774a571a521a5a185b175a1b4547181207120b497549774a571a521a5a175a1b480735471b497549774a571a5b475b175a1945471712095b7549774a521a5ba75a975a1759175a19470a250a2a082b762547195b75497b7a587a574a582a5a9759175b765b26575a265a254717120
private theorem box30498_13_gram84_checked : box30498_13_gram84.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram82_right = true :=
  Tree.checkToFrom_close_eq box30498_13_gram84_run (by decide +kernel)

def box30498_13_gram82 : Tree 12 := .split 12 0x95b7b762215042a66475b26576a275a265a270a250a2a072 5 10 (84032199868561) box30498_13_gram83 box30498_13_gram84
private theorem box30498_13_gram82_checked : box30498_13_gram82.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram78_right = true :=
  Tree.checkToFrom_split_eq box30498_13_gram82_run box30498_13_gram82_left_eq box30498_13_gram82_right_eq box30498_13_gram83_checked box30498_13_gram84_checked

def box30498_13_gram78 : Tree 12 := .split 8 0x54717120215070a250a2a082b7a582a5 2 10 (-87857717546406) box30498_13_gram79 box30498_13_gram82
theorem box30498_13_gram78_checked : box30498_13_gram78.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram77_left = true :=
  Tree.checkToFrom_split_eq box30498_13_gram78_run box30498_13_gram78_left_eq box30498_13_gram78_right_eq box30498_13_gram79_checked box30498_13_gram82_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
