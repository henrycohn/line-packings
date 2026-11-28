module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box12.Bounds

/-! # Gram checks for row 30498 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram66_left.bind (run row30498Orientation.signs 3 0x65a775a2a072))).map Grid.toRows)
private def box30498_12_gram67_run0 : Option (Grid 12) := box30498_12_gram67_run0Rows.map Grid.ofRows
private theorem box30498_12_gram67_run0_eq : (box30498_12_gram66_left.bind (run row30498Orientation.signs 3 0x65a775a2a072)) = box30498_12_gram67_run0 := by decide +kernel

private theorem box30498_12_gram67_run : box30498_12_gram66_left.bind (run row30498Orientation.signs 3 0x65a775a2a072) = box30498_12_gram67_run0 :=
  box30498_12_gram67_run0_eq

private def box30498_12_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram67_run0 0 0 5 10 (88724982390422) false).map Grid.toRows)
private def box30498_12_gram67_left : Option (Grid 12) := box30498_12_gram67_leftRows.map Grid.ofRows
private theorem box30498_12_gram67_left_eq : splitChild? row30498Orientation.signs box30498_12_gram67_run0 0 0 5 10 (88724982390422) false = box30498_12_gram67_left := by decide +kernel

private def box30498_12_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram67_run0 0 0 5 10 (88724982390422) true).map Grid.toRows)
private def box30498_12_gram67_right : Option (Grid 12) := box30498_12_gram67_rightRows.map Grid.ofRows
private theorem box30498_12_gram67_right_eq : splitChild? row30498Orientation.signs box30498_12_gram67_run0 0 0 5 10 (88724982390422) true = box30498_12_gram67_right := by decide +kernel

private def box30498_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram67_left.bind (run row30498Orientation.signs 5 0x215050a2a082b7a582a5))).map Grid.toRows)
private def box30498_12_gram68_run0 : Option (Grid 12) := box30498_12_gram68_run0Rows.map Grid.ofRows
private theorem box30498_12_gram68_run0_eq : (box30498_12_gram67_left.bind (run row30498Orientation.signs 5 0x215050a2a082b7a582a5)) = box30498_12_gram68_run0 := by decide +kernel

private theorem box30498_12_gram68_run : box30498_12_gram67_left.bind (run row30498Orientation.signs 5 0x215050a2a082b7a582a5) = box30498_12_gram68_run0 :=
  box30498_12_gram68_run0_eq

private def box30498_12_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram68_run0 0 0 2 10 (-87463589881359) false).map Grid.toRows)
private def box30498_12_gram68_left : Option (Grid 12) := box30498_12_gram68_leftRows.map Grid.ofRows
private theorem box30498_12_gram68_left_eq : splitChild? row30498Orientation.signs box30498_12_gram68_run0 0 0 2 10 (-87463589881359) false = box30498_12_gram68_left := by decide +kernel

private def box30498_12_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram68_run0 0 0 2 10 (-87463589881359) true).map Grid.toRows)
private def box30498_12_gram68_right : Option (Grid 12) := box30498_12_gram68_rightRows.map Grid.ofRows
private theorem box30498_12_gram68_right_eq : splitChild? row30498Orientation.signs box30498_12_gram68_run0 0 0 2 10 (-87463589881359) true = box30498_12_gram68_right := by decide +kernel

private def box30498_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram68_left.bind (run row30498Orientation.signs 32 0x543143a0a32040ba43b931b953a831a854b7a1b791b7b3a732a7ba97b497a39797a6b07696b574a581a5b7957495a9759675b475b175a1b495749174a954978360a2a382984254714051b04142a07120b7a9b0a995b792a732a7b497549797a584a574a592a542a590a540a59574a95470a250a15471a0514051b04142a021507120549774a571a5a1b4957470a2a38250a15471a0512150712092a7b497549774a571a5b475a1b470a25471a051504132a0b497549740a674a571a5b4756475b175a175a1b4a19454714051712091b7b497549774a521a5b475b175a194a3825471712095b75497a975a175917587a2a08260826072ba62b76275622150712095b7b2a582a5b765b26576a275a265a270a250a2a082a072))).map Grid.toRows)
private def box30498_12_gram69_run0 : Option (Grid 12) := box30498_12_gram69_run0Rows.map Grid.ofRows
private theorem box30498_12_gram69_run0_eq : (box30498_12_gram68_left.bind (run row30498Orientation.signs 32 0x543143a0a32040ba43b931b953a831a854b7a1b791b7b3a732a7ba97b497a39797a6b07696b574a581a5b7957495a9759675b475b175a1b495749174a954978360a2a382984254714051b04142a07120b7a9b0a995b792a732a7b497549797a584a574a592a542a590a540a59574a95470a250a15471a0514051b04142a021507120549774a571a5a1b4957470a2a38250a15471a0512150712092a7b497549774a571a5b475a1b470a25471a051504132a0b497549740a674a571a5b4756475b175a175a1b4a19454714051712091b7b497549774a521a5b475b175a194a3825471712095b75497a975a175917587a2a08260826072ba62b76275622150712095b7b2a582a5b765b26576a275a265a270a250a2a082a072)) = box30498_12_gram69_run0 := by decide +kernel

private def box30498_12_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram69_run0.bind (run row30498Orientation.signs 32 0x543143a0a32040ba43b931b953a831a854b7a1b791b7b3a732a7ba97b497a39797a6b07696b574a581a5b7957495a9759675b475b175a1b495749174a954978360a2a382984254714051b04142a07120b7a9b0a995b792a732a7b497549797a584a574a592a542a590a540a59574a95470a250a15471a0514051b04142a021507120549774a571a5a1b4957470a2a38250a15471a0512150712092a7b497549774a571a5b475a1b470a25471a051504132a0b497549740a674a571a5b4756475b175a175a1b4a19454714051712091b7b497549774a521a5))).map Grid.toRows)
private def box30498_12_gram69_run32 : Option (Grid 12) := box30498_12_gram69_run32Rows.map Grid.ofRows
private theorem box30498_12_gram69_run32_eq : (box30498_12_gram69_run0.bind (run row30498Orientation.signs 32 0x543143a0a32040ba43b931b953a831a854b7a1b791b7b3a732a7ba97b497a39797a6b07696b574a581a5b7957495a9759675b475b175a1b495749174a954978360a2a382984254714051b04142a07120b7a9b0a995b792a732a7b497549797a584a574a592a542a590a540a59574a95470a250a15471a0514051b04142a021507120549774a571a5a1b4957470a2a38250a15471a0512150712092a7b497549774a571a5b475a1b470a25471a051504132a0b497549740a674a571a5b4756475b175a175a1b4a19454714051712091b7b497549774a521a5)) = box30498_12_gram69_run32 := by decide +kernel

private def box30498_12_gram69_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram69_run32.bind (run row30498Orientation.signs 32 0x543143a0a32040ba43b931b953a831a854b7a1b791b7b3a732a7ba97b497a39797a6b07696b574a581a5b7957495a9759675b475b175a1b495749174a954978360a2a382984254714051b04142a07120b7a9b0a995b792a732a7b497549797a584a574a592a542a590a540a59574a95470a250a15471a0514051b04142a021507120549774a571a5a1b4957470a2a38250a15471a0512150))).map Grid.toRows)
private def box30498_12_gram69_run64 : Option (Grid 12) := box30498_12_gram69_run64Rows.map Grid.ofRows
private theorem box30498_12_gram69_run64_eq : (box30498_12_gram69_run32.bind (run row30498Orientation.signs 32 0x543143a0a32040ba43b931b953a831a854b7a1b791b7b3a732a7ba97b497a39797a6b07696b574a581a5b7957495a9759675b475b175a1b495749174a954978360a2a382984254714051b04142a07120b7a9b0a995b792a732a7b497549797a584a574a592a542a590a540a59574a95470a250a15471a0514051b04142a021507120549774a571a5a1b4957470a2a38250a15471a0512150)) = box30498_12_gram69_run64 := by decide +kernel

private def box30498_12_gram69_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram69_run64.bind (run row30498Orientation.signs 32 0x543143a0a32040ba43b931b953a831a854b7a1b791b7b3a732a7ba97b497a39797a6b07696b574a581a5b7957495a9759675b475b175a1b495749174a954978360a2a382984254714051b04142a07120b7a9b0a995b792a7))).map Grid.toRows)
private def box30498_12_gram69_run96 : Option (Grid 12) := box30498_12_gram69_run96Rows.map Grid.ofRows
private theorem box30498_12_gram69_run96_eq : (box30498_12_gram69_run64.bind (run row30498Orientation.signs 32 0x543143a0a32040ba43b931b953a831a854b7a1b791b7b3a732a7ba97b497a39797a6b07696b574a581a5b7957495a9759675b475b175a1b495749174a954978360a2a382984254714051b04142a07120b7a9b0a995b792a7)) = box30498_12_gram69_run96 := by decide +kernel

private def box30498_12_gram69_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram69_run96.bind (run row30498Orientation.signs 12 0x543143a0a32040ba43b931b953a831a854b7a1b791b7b3a7))).map Grid.toRows)
private def box30498_12_gram69_run128 : Option (Grid 12) := box30498_12_gram69_run128Rows.map Grid.ofRows
private theorem box30498_12_gram69_run128_eq : (box30498_12_gram69_run96.bind (run row30498Orientation.signs 12 0x543143a0a32040ba43b931b953a831a854b7a1b791b7b3a7)) = box30498_12_gram69_run128 := by decide +kernel

private theorem box30498_12_gram69_run : box30498_12_gram68_left.bind (run row30498Orientation.signs 140 0x543143a0a32040ba43b931b953a831a854b7a1b791b7b3a732a7ba97b497a39797a6b07696b574a581a5b7957495a9759675b475b175a1b495749174a954978360a2a382984254714051b04142a07120b7a9b0a995b792a732a7b497549797a584a574a592a542a590a540a59574a95470a250a15471a0514051b04142a021507120549774a571a5a1b4957470a2a38250a15471a0512150712092a7b497549774a571a5b475a1b470a25471a051504132a0b497549740a674a571a5b4756475b175a175a1b4a19454714051712091b7b497549774a521a5b475b175a194a3825471712095b75497a975a175917587a2a08260826072ba62b76275622150712095b7b2a582a5b765b26576a275a265a270a250a2a082a072) = box30498_12_gram69_run128 :=
  run_from_eq row30498Orientation.signs 32 108 0x543143a0a32040ba43b931b953a831a854b7a1b791b7b3a732a7ba97b497a39797a6b07696b574a581a5b7957495a9759675b475b175a1b495749174a954978360a2a382984254714051b04142a07120b7a9b0a995b792a732a7b497549797a584a574a592a542a590a540a59574a95470a250a15471a0514051b04142a021507120549774a571a5a1b4957470a2a38250a15471a0512150712092a7b497549774a571a5b475a1b470a25471a051504132a0b497549740a674a571a5b4756475b175a175a1b4a19454714051712091b7b497549774a521a5b475b175a194a3825471712095b75497a975a175917587a2a08260826072ba62b76275622150712095b7b2a582a5b765b26576a275a265a270a250a2a082a072 box30498_12_gram69_run0_eq (run_from_eq row30498Orientation.signs 32 76 0x543143a0a32040ba43b931b953a831a854b7a1b791b7b3a732a7ba97b497a39797a6b07696b574a581a5b7957495a9759675b475b175a1b495749174a954978360a2a382984254714051b04142a07120b7a9b0a995b792a732a7b497549797a584a574a592a542a590a540a59574a95470a250a15471a0514051b04142a021507120549774a571a5a1b4957470a2a38250a15471a0512150712092a7b497549774a571a5b475a1b470a25471a051504132a0b497549740a674a571a5b4756475b175a175a1b4a19454714051712091b7b497549774a521a5 box30498_12_gram69_run32_eq (run_from_eq row30498Orientation.signs 32 44 0x543143a0a32040ba43b931b953a831a854b7a1b791b7b3a732a7ba97b497a39797a6b07696b574a581a5b7957495a9759675b475b175a1b495749174a954978360a2a382984254714051b04142a07120b7a9b0a995b792a732a7b497549797a584a574a592a542a590a540a59574a95470a250a15471a0514051b04142a021507120549774a571a5a1b4957470a2a38250a15471a0512150 box30498_12_gram69_run64_eq (run_from_eq row30498Orientation.signs 32 12 0x543143a0a32040ba43b931b953a831a854b7a1b791b7b3a732a7ba97b497a39797a6b07696b574a581a5b7957495a9759675b475b175a1b495749174a954978360a2a382984254714051b04142a07120b7a9b0a995b792a7 box30498_12_gram69_run96_eq (box30498_12_gram69_run128_eq))))

def box30498_12_gram69 : Tree 12 := .close 140 0x543143a0a32040ba43b931b953a831a854b7a1b791b7b3a732a7ba97b497a39797a6b07696b574a581a5b7957495a9759675b475b175a1b495749174a954978360a2a382984254714051b04142a07120b7a9b0a995b792a732a7b497549797a584a574a592a542a590a540a59574a95470a250a15471a0514051b04142a021507120549774a571a5a1b4957470a2a38250a15471a0512150712092a7b497549774a571a5b475a1b470a25471a051504132a0b497549740a674a571a5b4756475b175a175a1b4a19454714051712091b7b497549774a521a5b475b175a194a3825471712095b75497a975a175917587a2a08260826072ba62b76275622150712095b7b2a582a5b765b26576a275a265a270a250a2a082a072
private theorem box30498_12_gram69_checked : box30498_12_gram69.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram68_left = true :=
  Tree.checkToFrom_close_eq box30498_12_gram69_run (by decide +kernel)

private def box30498_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram68_right.bind (run row30498Orientation.signs 32 0xb497549774a571a521a5a1b45471b497549774a55471549774a571a5a1b45471b497549774a55471549774a571a5a1b45471b497549774a5b475a1945471549774a571a59175a1947194549774a5a975b175a17591755471712095b7807387a270a2a082ba62b762215042a682a56475b26576a275a265a250a2a072))).map Grid.toRows)
private def box30498_12_gram70_run0 : Option (Grid 12) := box30498_12_gram70_run0Rows.map Grid.ofRows
private theorem box30498_12_gram70_run0_eq : (box30498_12_gram68_right.bind (run row30498Orientation.signs 32 0xb497549774a571a521a5a1b45471b497549774a55471549774a571a5a1b45471b497549774a55471549774a571a5a1b45471b497549774a5b475a1945471549774a571a59175a1947194549774a5a975b175a17591755471712095b7807387a270a2a082ba62b762215042a682a56475b26576a275a265a250a2a072)) = box30498_12_gram70_run0 := by decide +kernel

private def box30498_12_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram70_run0.bind (run row30498Orientation.signs 30 0xb497549774a571a521a5a1b45471b497549774a55471549774a571a5a1b45471b497549774a55471549774a571a5a1b45471b497549774a5b475a194))).map Grid.toRows)
private def box30498_12_gram70_run32 : Option (Grid 12) := box30498_12_gram70_run32Rows.map Grid.ofRows
private theorem box30498_12_gram70_run32_eq : (box30498_12_gram70_run0.bind (run row30498Orientation.signs 30 0xb497549774a571a521a5a1b45471b497549774a55471549774a571a5a1b45471b497549774a55471549774a571a5a1b45471b497549774a5b475a194)) = box30498_12_gram70_run32 := by decide +kernel

private theorem box30498_12_gram70_run : box30498_12_gram68_right.bind (run row30498Orientation.signs 62 0xb497549774a571a521a5a1b45471b497549774a55471549774a571a5a1b45471b497549774a55471549774a571a5a1b45471b497549774a5b475a1945471549774a571a59175a1947194549774a5a975b175a17591755471712095b7807387a270a2a082ba62b762215042a682a56475b26576a275a265a250a2a072) = box30498_12_gram70_run32 :=
  run_from_eq row30498Orientation.signs 32 30 0xb497549774a571a521a5a1b45471b497549774a55471549774a571a5a1b45471b497549774a55471549774a571a5a1b45471b497549774a5b475a1945471549774a571a59175a1947194549774a5a975b175a17591755471712095b7807387a270a2a082ba62b762215042a682a56475b26576a275a265a250a2a072 box30498_12_gram70_run0_eq (box30498_12_gram70_run32_eq)

private def box30498_12_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram70_run32 0 0 5 10 (84286638039996) false).map Grid.toRows)
private def box30498_12_gram70_left : Option (Grid 12) := box30498_12_gram70_leftRows.map Grid.ofRows
private theorem box30498_12_gram70_left_eq : splitChild? row30498Orientation.signs box30498_12_gram70_run32 0 0 5 10 (84286638039996) false = box30498_12_gram70_left := by decide +kernel

private def box30498_12_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram70_run32 0 0 5 10 (84286638039996) true).map Grid.toRows)
private def box30498_12_gram70_right : Option (Grid 12) := box30498_12_gram70_rightRows.map Grid.ofRows
private theorem box30498_12_gram70_right_eq : splitChild? row30498Orientation.signs box30498_12_gram70_run32 0 0 5 10 (84286638039996) true = box30498_12_gram70_right := by decide +kernel

private def box30498_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram70_left.bind (run row30498Orientation.signs 12 0x821081a521a5a1b48073b49787a574a582a5b76575a265a2))).map Grid.toRows)
private def box30498_12_gram71_run0 : Option (Grid 12) := box30498_12_gram71_run0Rows.map Grid.ofRows
private theorem box30498_12_gram71_run0_eq : (box30498_12_gram70_left.bind (run row30498Orientation.signs 12 0x821081a521a5a1b48073b49787a574a582a5b76575a265a2)) = box30498_12_gram71_run0 := by decide +kernel

private theorem box30498_12_gram71_run : box30498_12_gram70_left.bind (run row30498Orientation.signs 12 0x821081a521a5a1b48073b49787a574a582a5b76575a265a2) = box30498_12_gram71_run0 :=
  box30498_12_gram71_run0_eq

def box30498_12_gram71 : Tree 12 := .close 12 0x821081a521a5a1b48073b49787a574a582a5b76575a265a2
private theorem box30498_12_gram71_checked : box30498_12_gram71.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram70_left = true :=
  Tree.checkToFrom_close_eq box30498_12_gram71_run (by decide +kernel)

private def box30498_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram70_right.bind (run row30498Orientation.signs 32 0x908390739842974242819271845180515041842150214021218081207120549797a574a592a542a581a571a521a590a540a5a1859175a1b491a4a9549783807370a298425471a0514051812092ba95b792a7b4975497b7a587a584a574a592a582a542a571a521a5a185ba75a975b475b175b765b265a1b49574a95475a265a250a254718120))).map Grid.toRows)
private def box30498_12_gram72_run0 : Option (Grid 12) := box30498_12_gram72_run0Rows.map Grid.ofRows
private theorem box30498_12_gram72_run0_eq : (box30498_12_gram70_right.bind (run row30498Orientation.signs 32 0x908390739842974242819271845180515041842150214021218081207120549797a574a592a542a581a571a521a590a540a5a1859175a1b491a4a9549783807370a298425471a0514051812092ba95b792a7b4975497b7a587a584a574a592a582a542a571a521a5a185ba75a975b475b175b765b265a1b49574a95475a265a250a254718120)) = box30498_12_gram72_run0 := by decide +kernel

private def box30498_12_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram72_run0.bind (run row30498Orientation.signs 32 0x908390739842974242819271845180515041842150214021218081207120549797a574a592a542a581a571a521a590a540a5a1859175a1b491a4a9549783807370a298425471))).map Grid.toRows)
private def box30498_12_gram72_run32 : Option (Grid 12) := box30498_12_gram72_run32Rows.map Grid.ofRows
private theorem box30498_12_gram72_run32_eq : (box30498_12_gram72_run0.bind (run row30498Orientation.signs 32 0x908390739842974242819271845180515041842150214021218081207120549797a574a592a542a581a571a521a590a540a5a1859175a1b491a4a9549783807370a298425471)) = box30498_12_gram72_run32 := by decide +kernel

private def box30498_12_gram72_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram72_run32.bind (run row30498Orientation.signs 3 0x908390739842))).map Grid.toRows)
private def box30498_12_gram72_run64 : Option (Grid 12) := box30498_12_gram72_run64Rows.map Grid.ofRows
private theorem box30498_12_gram72_run64_eq : (box30498_12_gram72_run32.bind (run row30498Orientation.signs 3 0x908390739842)) = box30498_12_gram72_run64 := by decide +kernel

private theorem box30498_12_gram72_run : box30498_12_gram70_right.bind (run row30498Orientation.signs 67 0x908390739842974242819271845180515041842150214021218081207120549797a574a592a542a581a571a521a590a540a5a1859175a1b491a4a9549783807370a298425471a0514051812092ba95b792a7b4975497b7a587a584a574a592a582a542a571a521a5a185ba75a975b475b175b765b265a1b49574a95475a265a250a254718120) = box30498_12_gram72_run64 :=
  run_from_eq row30498Orientation.signs 32 35 0x908390739842974242819271845180515041842150214021218081207120549797a574a592a542a581a571a521a590a540a5a1859175a1b491a4a9549783807370a298425471a0514051812092ba95b792a7b4975497b7a587a584a574a592a582a542a571a521a5a185ba75a975b475b175b765b265a1b49574a95475a265a250a254718120 box30498_12_gram72_run0_eq (run_from_eq row30498Orientation.signs 32 3 0x908390739842974242819271845180515041842150214021218081207120549797a574a592a542a581a571a521a590a540a5a1859175a1b491a4a9549783807370a298425471 box30498_12_gram72_run32_eq (box30498_12_gram72_run64_eq))

def box30498_12_gram72 : Tree 12 := .close 67 0x908390739842974242819271845180515041842150214021218081207120549797a574a592a542a581a571a521a590a540a5a1859175a1b491a4a9549783807370a298425471a0514051812092ba95b792a7b4975497b7a587a584a574a592a582a542a571a521a5a185ba75a975b475b175b765b265a1b49574a95475a265a250a254718120
private theorem box30498_12_gram72_checked : box30498_12_gram72.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram70_right = true :=
  Tree.checkToFrom_close_eq box30498_12_gram72_run (by decide +kernel)

def box30498_12_gram70 : Tree 12 := .split 62 0xb497549774a571a521a5a1b45471b497549774a55471549774a571a5a1b45471b497549774a55471549774a571a5a1b45471b497549774a5b475a1945471549774a571a59175a1947194549774a5a975b175a17591755471712095b7807387a270a2a082ba62b762215042a682a56475b26576a275a265a250a2a072 5 10 (84286638039996) box30498_12_gram71 box30498_12_gram72
private theorem box30498_12_gram70_checked : box30498_12_gram70.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram68_right = true :=
  Tree.checkToFrom_split_eq box30498_12_gram70_run box30498_12_gram70_left_eq box30498_12_gram70_right_eq box30498_12_gram71_checked box30498_12_gram72_checked

def box30498_12_gram68 : Tree 12 := .split 5 0x215050a2a082b7a582a5 2 10 (-87463589881359) box30498_12_gram69 box30498_12_gram70
private theorem box30498_12_gram68_checked : box30498_12_gram68.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram67_left = true :=
  Tree.checkToFrom_split_eq box30498_12_gram68_run box30498_12_gram68_left_eq box30498_12_gram68_right_eq box30498_12_gram69_checked box30498_12_gram70_checked

private def box30498_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram67_right.bind (run row30498Orientation.signs 4 0xb052215050a8b7a5))).map Grid.toRows)
private def box30498_12_gram73_run0 : Option (Grid 12) := box30498_12_gram73_run0Rows.map Grid.ofRows
private theorem box30498_12_gram73_run0_eq : (box30498_12_gram67_right.bind (run row30498Orientation.signs 4 0xb052215050a8b7a5)) = box30498_12_gram73_run0 := by decide +kernel

private theorem box30498_12_gram73_run : box30498_12_gram67_right.bind (run row30498Orientation.signs 4 0xb052215050a8b7a5) = box30498_12_gram73_run0 :=
  box30498_12_gram73_run0_eq

private def box30498_12_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram73_run0 0 0 2 10 (-87463589881359) false).map Grid.toRows)
private def box30498_12_gram73_left : Option (Grid 12) := box30498_12_gram73_leftRows.map Grid.ofRows
private theorem box30498_12_gram73_left_eq : splitChild? row30498Orientation.signs box30498_12_gram73_run0 0 0 2 10 (-87463589881359) false = box30498_12_gram73_left := by decide +kernel

private def box30498_12_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram73_run0 0 0 2 10 (-87463589881359) true).map Grid.toRows)
private def box30498_12_gram73_right : Option (Grid 12) := box30498_12_gram73_rightRows.map Grid.ofRows
private theorem box30498_12_gram73_right_eq : splitChild? row30498Orientation.signs box30498_12_gram73_run0 0 0 2 10 (-87463589881359) true = box30498_12_gram73_right := by decide +kernel

private def box30498_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram73_left.bind (run row30498Orientation.signs 26 0x712042a66475a08260826072b0525471405171b071502150712050a8b2a582a5b0a576a275a265a2b0a270a250a2a082a072ba62))).map Grid.toRows)
private def box30498_12_gram74_run0 : Option (Grid 12) := box30498_12_gram74_run0Rows.map Grid.ofRows
private theorem box30498_12_gram74_run0_eq : (box30498_12_gram73_left.bind (run row30498Orientation.signs 26 0x712042a66475a08260826072b0525471405171b071502150712050a8b2a582a5b0a576a275a265a2b0a270a250a2a082a072ba62)) = box30498_12_gram74_run0 := by decide +kernel

private theorem box30498_12_gram74_run : box30498_12_gram73_left.bind (run row30498Orientation.signs 26 0x712042a66475a08260826072b0525471405171b071502150712050a8b2a582a5b0a576a275a265a2b0a270a250a2a082a072ba62) = box30498_12_gram74_run0 :=
  box30498_12_gram74_run0_eq

private def box30498_12_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram74_run0 0 0 5 10 (93163326740848) false).map Grid.toRows)
private def box30498_12_gram74_left : Option (Grid 12) := box30498_12_gram74_leftRows.map Grid.ofRows
private theorem box30498_12_gram74_left_eq : splitChild? row30498Orientation.signs box30498_12_gram74_run0 0 0 5 10 (93163326740848) false = box30498_12_gram74_left := by decide +kernel

private def box30498_12_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram74_run0 0 0 5 10 (93163326740848) true).map Grid.toRows)
private def box30498_12_gram74_right : Option (Grid 12) := box30498_12_gram74_rightRows.map Grid.ofRows
private theorem box30498_12_gram74_right_eq : splitChild? row30498Orientation.signs box30498_12_gram74_run0 0 0 5 10 (93163326740848) true = box30498_12_gram74_right := by decide +kernel

private def box30498_12_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram74_left.bind (run row30498Orientation.signs 32 0x76b5b7959574978398425471712092a784a574a592a542a571a521a5a175a1b4a194a9545471712092a7b497549774a571a521a5b175a1759175a194719454712150712095b75497a975b475917570a250a2a082ba62b76271b0215095b787a582a5b765b265b06575a265a250a2))).map Grid.toRows)
private def box30498_12_gram75_run0 : Option (Grid 12) := box30498_12_gram75_run0Rows.map Grid.ofRows
private theorem box30498_12_gram75_run0_eq : (box30498_12_gram74_left.bind (run row30498Orientation.signs 32 0x76b5b7959574978398425471712092a784a574a592a542a571a521a5a175a1b4a194a9545471712092a7b497549774a571a521a5b175a1759175a194719454712150712095b75497a975b475917570a250a2a082ba62b76271b0215095b787a582a5b765b265b06575a265a250a2)) = box30498_12_gram75_run0 := by decide +kernel

private def box30498_12_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram75_run0.bind (run row30498Orientation.signs 23 0x76b5b7959574978398425471712092a784a574a592a542a571a521a5a175a1b4a194a9545471712092a7b4975497))).map Grid.toRows)
private def box30498_12_gram75_run32 : Option (Grid 12) := box30498_12_gram75_run32Rows.map Grid.ofRows
private theorem box30498_12_gram75_run32_eq : (box30498_12_gram75_run0.bind (run row30498Orientation.signs 23 0x76b5b7959574978398425471712092a784a574a592a542a571a521a5a175a1b4a194a9545471712092a7b4975497)) = box30498_12_gram75_run32 := by decide +kernel

private theorem box30498_12_gram75_run : box30498_12_gram74_left.bind (run row30498Orientation.signs 55 0x76b5b7959574978398425471712092a784a574a592a542a571a521a5a175a1b4a194a9545471712092a7b497549774a571a521a5b175a1759175a194719454712150712095b75497a975b475917570a250a2a082ba62b76271b0215095b787a582a5b765b265b06575a265a250a2) = box30498_12_gram75_run32 :=
  run_from_eq row30498Orientation.signs 32 23 0x76b5b7959574978398425471712092a784a574a592a542a571a521a5a175a1b4a194a9545471712092a7b497549774a571a521a5b175a1759175a194719454712150712095b75497a975b475917570a250a2a082ba62b76271b0215095b787a582a5b765b265b06575a265a250a2 box30498_12_gram75_run0_eq (box30498_12_gram75_run32_eq)

def box30498_12_gram75 : Tree 12 := .close 55 0x76b5b7959574978398425471712092a784a574a592a542a571a521a5a175a1b4a194a9545471712092a7b497549774a571a521a5b175a1759175a194719454712150712095b75497a975b475917570a250a2a082ba62b76271b0215095b787a582a5b765b265b06575a265a250a2
private theorem box30498_12_gram75_checked : box30498_12_gram75.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram74_left = true :=
  Tree.checkToFrom_close_eq box30498_12_gram75_run (by decide +kernel)

private def box30498_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram74_right.bind (run row30498Orientation.signs 32 0x957696b59574978398425471712092ba95b792a784a574a542a5a9757194a95497839842547171b021502140712092ba40a684a521a5b17591759274a954a9425041a1b071b064a042a0ba6021507120541095b792b640a69675b17564a270a2a0826082b762b05240515041215050a895b740a6b7a587a5b2a582a542a5b765b26575a265a254a250a2))).map Grid.toRows)
private def box30498_12_gram76_run0 : Option (Grid 12) := box30498_12_gram76_run0Rows.map Grid.ofRows
private theorem box30498_12_gram76_run0_eq : (box30498_12_gram74_right.bind (run row30498Orientation.signs 32 0x957696b59574978398425471712092ba95b792a784a574a542a5a9757194a95497839842547171b021502140712092ba40a684a521a5b17591759274a954a9425041a1b071b064a042a0ba6021507120541095b792b640a69675b17564a270a2a0826082b762b05240515041215050a895b740a6b7a587a5b2a582a542a5b765b26575a265a254a250a2)) = box30498_12_gram76_run0 := by decide +kernel

private def box30498_12_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram76_run0.bind (run row30498Orientation.signs 32 0x957696b59574978398425471712092ba95b792a784a574a542a5a9757194a95497839842547171b021502140712092ba40a684a521a5b17591759274a954a9425041a1b071b064a042a0))).map Grid.toRows)
private def box30498_12_gram76_run32 : Option (Grid 12) := box30498_12_gram76_run32Rows.map Grid.ofRows
private theorem box30498_12_gram76_run32_eq : (box30498_12_gram76_run0.bind (run row30498Orientation.signs 32 0x957696b59574978398425471712092ba95b792a784a574a542a5a9757194a95497839842547171b021502140712092ba40a684a521a5b17591759274a954a9425041a1b071b064a042a0)) = box30498_12_gram76_run32 := by decide +kernel

private def box30498_12_gram76_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram76_run32.bind (run row30498Orientation.signs 5 0x957696b5957497839842))).map Grid.toRows)
private def box30498_12_gram76_run64 : Option (Grid 12) := box30498_12_gram76_run64Rows.map Grid.ofRows
private theorem box30498_12_gram76_run64_eq : (box30498_12_gram76_run32.bind (run row30498Orientation.signs 5 0x957696b5957497839842)) = box30498_12_gram76_run64 := by decide +kernel

private theorem box30498_12_gram76_run : box30498_12_gram74_right.bind (run row30498Orientation.signs 69 0x957696b59574978398425471712092ba95b792a784a574a542a5a9757194a95497839842547171b021502140712092ba40a684a521a5b17591759274a954a9425041a1b071b064a042a0ba6021507120541095b792b640a69675b17564a270a2a0826082b762b05240515041215050a895b740a6b7a587a5b2a582a542a5b765b26575a265a254a250a2) = box30498_12_gram76_run64 :=
  run_from_eq row30498Orientation.signs 32 37 0x957696b59574978398425471712092ba95b792a784a574a542a5a9757194a95497839842547171b021502140712092ba40a684a521a5b17591759274a954a9425041a1b071b064a042a0ba6021507120541095b792b640a69675b17564a270a2a0826082b762b05240515041215050a895b740a6b7a587a5b2a582a542a5b765b26575a265a254a250a2 box30498_12_gram76_run0_eq (run_from_eq row30498Orientation.signs 32 5 0x957696b59574978398425471712092ba95b792a784a574a542a5a9757194a95497839842547171b021502140712092ba40a684a521a5b17591759274a954a9425041a1b071b064a042a0 box30498_12_gram76_run32_eq (box30498_12_gram76_run64_eq))

def box30498_12_gram76 : Tree 12 := .close 69 0x957696b59574978398425471712092ba95b792a784a574a542a5a9757194a95497839842547171b021502140712092ba40a684a521a5b17591759274a954a9425041a1b071b064a042a0ba6021507120541095b792b640a69675b17564a270a2a0826082b762b05240515041215050a895b740a6b7a587a5b2a582a542a5b765b26575a265a254a250a2
private theorem box30498_12_gram76_checked : box30498_12_gram76.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram74_right = true :=
  Tree.checkToFrom_close_eq box30498_12_gram76_run (by decide +kernel)

def box30498_12_gram74 : Tree 12 := .split 26 0x712042a66475a08260826072b0525471405171b071502150712050a8b2a582a5b0a576a275a265a2b0a270a250a2a082a072ba62 5 10 (93163326740848) box30498_12_gram75 box30498_12_gram76
private theorem box30498_12_gram74_checked : box30498_12_gram74.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram73_left = true :=
  Tree.checkToFrom_split_eq box30498_12_gram74_run box30498_12_gram74_left_eq box30498_12_gram74_right_eq box30498_12_gram75_checked box30498_12_gram76_checked

private def box30498_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram73_right.bind (run row30498Orientation.signs 12 0x54717120215042a6647570a250a2a08282a576a265a2a072))).map Grid.toRows)
private def box30498_12_gram77_run0 : Option (Grid 12) := box30498_12_gram77_run0Rows.map Grid.ofRows
private theorem box30498_12_gram77_run0_eq : (box30498_12_gram73_right.bind (run row30498Orientation.signs 12 0x54717120215042a6647570a250a2a08282a576a265a2a072)) = box30498_12_gram77_run0 := by decide +kernel

private theorem box30498_12_gram77_run : box30498_12_gram73_right.bind (run row30498Orientation.signs 12 0x54717120215042a6647570a250a2a08282a576a265a2a072) = box30498_12_gram77_run0 :=
  box30498_12_gram77_run0_eq

private def box30498_12_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram77_run0 0 0 5 10 (93163326740848) false).map Grid.toRows)
private def box30498_12_gram77_left : Option (Grid 12) := box30498_12_gram77_leftRows.map Grid.ofRows
private theorem box30498_12_gram77_left_eq : splitChild? row30498Orientation.signs box30498_12_gram77_run0 0 0 5 10 (93163326740848) false = box30498_12_gram77_left := by decide +kernel

private def box30498_12_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram77_run0 0 0 5 10 (93163326740848) true).map Grid.toRows)
private def box30498_12_gram77_right : Option (Grid 12) := box30498_12_gram77_rightRows.map Grid.ofRows
private theorem box30498_12_gram77_right_eq : splitChild? row30498Orientation.signs box30498_12_gram77_run0 0 0 5 10 (93163326740848) true = box30498_12_gram77_right := by decide +kernel

private def box30498_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram77_left.bind (run row30498Orientation.signs 32 0xa054547140515041712040ba54b7b49774a521a5b795a185b4759574978370a298425471a05142808120712092ba92a7549784a574a592a542a571a521a5a185a1b4a9545471405181207120b497549774a571a521a5a175a1b4a19454717120b497549774a521a5a975b475b175a1759175a1947194547171b0712095b75497ba75a975b17591758073b0a270a2a082b762215095b7b7a587a582a5ba75b765b26575a265a250a2))).map Grid.toRows)
private def box30498_12_gram78_run0 : Option (Grid 12) := box30498_12_gram78_run0Rows.map Grid.ofRows
private theorem box30498_12_gram78_run0_eq : (box30498_12_gram77_left.bind (run row30498Orientation.signs 32 0xa054547140515041712040ba54b7b49774a521a5b795a185b4759574978370a298425471a05142808120712092ba92a7549784a574a592a542a571a521a5a185a1b4a9545471405181207120b497549774a571a521a5a175a1b4a19454717120b497549774a521a5a975b475b175a1759175a1947194547171b0712095b75497ba75a975b17591758073b0a270a2a082b762215095b7b7a587a582a5ba75b765b26575a265a250a2)) = box30498_12_gram78_run0 := by decide +kernel

private def box30498_12_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram78_run0.bind (run row30498Orientation.signs 32 0xa054547140515041712040ba54b7b49774a521a5b795a185b4759574978370a298425471a05142808120712092ba92a7549784a574a592a542a571a521a5a185a1b4a9545471405181207120b497549774a571a521a5a175a1b4a19454717120b497549774a521a5))).map Grid.toRows)
private def box30498_12_gram78_run32 : Option (Grid 12) := box30498_12_gram78_run32Rows.map Grid.ofRows
private theorem box30498_12_gram78_run32_eq : (box30498_12_gram78_run0.bind (run row30498Orientation.signs 32 0xa054547140515041712040ba54b7b49774a521a5b795a185b4759574978370a298425471a05142808120712092ba92a7549784a574a592a542a571a521a5a185a1b4a9545471405181207120b497549774a571a521a5a175a1b4a19454717120b497549774a521a5)) = box30498_12_gram78_run32 := by decide +kernel

private def box30498_12_gram78_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram78_run32.bind (run row30498Orientation.signs 20 0xa054547140515041712040ba54b7b49774a521a5b795a185b4759574978370a298425471a0514280))).map Grid.toRows)
private def box30498_12_gram78_run64 : Option (Grid 12) := box30498_12_gram78_run64Rows.map Grid.ofRows
private theorem box30498_12_gram78_run64_eq : (box30498_12_gram78_run32.bind (run row30498Orientation.signs 20 0xa054547140515041712040ba54b7b49774a521a5b795a185b4759574978370a298425471a0514280)) = box30498_12_gram78_run64 := by decide +kernel

private theorem box30498_12_gram78_run : box30498_12_gram77_left.bind (run row30498Orientation.signs 84 0xa054547140515041712040ba54b7b49774a521a5b795a185b4759574978370a298425471a05142808120712092ba92a7549784a574a592a542a571a521a5a185a1b4a9545471405181207120b497549774a571a521a5a175a1b4a19454717120b497549774a521a5a975b475b175a1759175a1947194547171b0712095b75497ba75a975b17591758073b0a270a2a082b762215095b7b7a587a582a5ba75b765b26575a265a250a2) = box30498_12_gram78_run64 :=
  run_from_eq row30498Orientation.signs 32 52 0xa054547140515041712040ba54b7b49774a521a5b795a185b4759574978370a298425471a05142808120712092ba92a7549784a574a592a542a571a521a5a185a1b4a9545471405181207120b497549774a571a521a5a175a1b4a19454717120b497549774a521a5a975b475b175a1759175a1947194547171b0712095b75497ba75a975b17591758073b0a270a2a082b762215095b7b7a587a582a5ba75b765b26575a265a250a2 box30498_12_gram78_run0_eq (run_from_eq row30498Orientation.signs 32 20 0xa054547140515041712040ba54b7b49774a521a5b795a185b4759574978370a298425471a05142808120712092ba92a7549784a574a592a542a571a521a5a185a1b4a9545471405181207120b497549774a571a521a5a175a1b4a19454717120b497549774a521a5 box30498_12_gram78_run32_eq (box30498_12_gram78_run64_eq))

def box30498_12_gram78 : Tree 12 := .close 84 0xa054547140515041712040ba54b7b49774a521a5b795a185b4759574978370a298425471a05142808120712092ba92a7549784a574a592a542a571a521a5a185a1b4a9545471405181207120b497549774a571a521a5a175a1b4a19454717120b497549774a521a5a975b475b175a1759175a1947194547171b0712095b75497ba75a975b17591758073b0a270a2a082b762215095b7b7a587a582a5ba75b765b26575a265a250a2
private theorem box30498_12_gram78_checked : box30498_12_gram78.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram77_left = true :=
  Tree.checkToFrom_close_eq box30498_12_gram78_run (by decide +kernel)

private def box30498_12_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram77_right.bind (run row30498Orientation.signs 18 0x7120a1b071b0215070a250a2a082b05295b782a5ba756475b175b765b26575a265a250a2))).map Grid.toRows)
private def box30498_12_gram79_run0 : Option (Grid 12) := box30498_12_gram79_run0Rows.map Grid.ofRows
private theorem box30498_12_gram79_run0_eq : (box30498_12_gram77_right.bind (run row30498Orientation.signs 18 0x7120a1b071b0215070a250a2a082b05295b782a5ba756475b175b765b26575a265a250a2)) = box30498_12_gram79_run0 := by decide +kernel

private theorem box30498_12_gram79_run : box30498_12_gram77_right.bind (run row30498Orientation.signs 18 0x7120a1b071b0215070a250a2a082b05295b782a5ba756475b175b765b26575a265a250a2) = box30498_12_gram79_run0 :=
  box30498_12_gram79_run0_eq

private def box30498_12_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram79_run0 0 0 2 10 (-84696524954227) false).map Grid.toRows)
private def box30498_12_gram79_left : Option (Grid 12) := box30498_12_gram79_leftRows.map Grid.ofRows
private theorem box30498_12_gram79_left_eq : splitChild? row30498Orientation.signs box30498_12_gram79_run0 0 0 2 10 (-84696524954227) false = box30498_12_gram79_left := by decide +kernel

private def box30498_12_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram79_run0 0 0 2 10 (-84696524954227) true).map Grid.toRows)
private def box30498_12_gram79_right : Option (Grid 12) := box30498_12_gram79_rightRows.map Grid.ofRows
private theorem box30498_12_gram79_right_eq : splitChild? row30498Orientation.signs box30498_12_gram79_run0 0 0 2 10 (-84696524954227) true = box30498_12_gram79_right := by decide +kernel

private def box30498_12_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram79_left.bind (run row30498Orientation.signs 32 0x957696b5957497839842547184a042a04280712092ba92b640a698a584a574a521a5967571b4a954807387a2607254714051a1b02150712095b754b7b49742a682a521a5ba75a975b475b175a175b765b26576a275a265a2b0a270a250a2a082a072))).map Grid.toRows)
private def box30498_12_gram80_run0 : Option (Grid 12) := box30498_12_gram80_run0Rows.map Grid.ofRows
private theorem box30498_12_gram80_run0_eq : (box30498_12_gram79_left.bind (run row30498Orientation.signs 32 0x957696b5957497839842547184a042a04280712092ba92b640a698a584a574a521a5967571b4a954807387a2607254714051a1b02150712095b754b7b49742a682a521a5ba75a975b475b175a175b765b26576a275a265a2b0a270a250a2a082a072)) = box30498_12_gram80_run0 := by decide +kernel

private def box30498_12_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram80_run0.bind (run row30498Orientation.signs 17 0x957696b5957497839842547184a042a04280712092ba92b640a698a584a574a521a5))).map Grid.toRows)
private def box30498_12_gram80_run32 : Option (Grid 12) := box30498_12_gram80_run32Rows.map Grid.ofRows
private theorem box30498_12_gram80_run32_eq : (box30498_12_gram80_run0.bind (run row30498Orientation.signs 17 0x957696b5957497839842547184a042a04280712092ba92b640a698a584a574a521a5)) = box30498_12_gram80_run32 := by decide +kernel

private theorem box30498_12_gram80_run : box30498_12_gram79_left.bind (run row30498Orientation.signs 49 0x957696b5957497839842547184a042a04280712092ba92b640a698a584a574a521a5967571b4a954807387a2607254714051a1b02150712095b754b7b49742a682a521a5ba75a975b475b175a175b765b26576a275a265a2b0a270a250a2a082a072) = box30498_12_gram80_run32 :=
  run_from_eq row30498Orientation.signs 32 17 0x957696b5957497839842547184a042a04280712092ba92b640a698a584a574a521a5967571b4a954807387a2607254714051a1b02150712095b754b7b49742a682a521a5ba75a975b475b175a175b765b26576a275a265a2b0a270a250a2a082a072 box30498_12_gram80_run0_eq (box30498_12_gram80_run32_eq)

def box30498_12_gram80 : Tree 12 := .close 49 0x957696b5957497839842547184a042a04280712092ba92b640a698a584a574a521a5967571b4a954807387a2607254714051a1b02150712095b754b7b49742a682a521a5ba75a975b475b175a175b765b26576a275a265a2b0a270a250a2a082a072
private theorem box30498_12_gram80_checked : box30498_12_gram80.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram79_left = true :=
  Tree.checkToFrom_close_eq box30498_12_gram80_run (by decide +kernel)

private def box30498_12_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram79_right.bind (run row30498Orientation.signs 32 0x432132a021803140431040baa3b943b942a9b3a792a732a7ba97b497a39792b6318696b597a574a581a521a5a9759675b4756175a1b461a4b0a4a1949574a95497838073985398425471b3714051a1b064a042a0712092ba63a7b4975497a38792b640a684a574a542a521a5a9759675a375b175917571b4a194a95487a286a2b0a270a2a08260825471405171b02150712053a895b754b791b7b497a38742a687a574a582a521a5ba75a975b475b175a175b765b265807387a276a275a265a2b0a270a250a2a072ba625471))).map Grid.toRows)
private def box30498_12_gram81_run0 : Option (Grid 12) := box30498_12_gram81_run0Rows.map Grid.ofRows
private theorem box30498_12_gram81_run0_eq : (box30498_12_gram79_right.bind (run row30498Orientation.signs 32 0x432132a021803140431040baa3b943b942a9b3a792a732a7ba97b497a39792b6318696b597a574a581a521a5a9759675b4756175a1b461a4b0a4a1949574a95497838073985398425471b3714051a1b064a042a0712092ba63a7b4975497a38792b640a684a574a542a521a5a9759675a375b175917571b4a194a95487a286a2b0a270a2a08260825471405171b02150712053a895b754b791b7b497a38742a687a574a582a521a5ba75a975b475b175a175b765b265807387a276a275a265a2b0a270a250a2a072ba625471)) = box30498_12_gram81_run0 := by decide +kernel

private def box30498_12_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram81_run0.bind (run row30498Orientation.signs 32 0x432132a021803140431040baa3b943b942a9b3a792a732a7ba97b497a39792b6318696b597a574a581a521a5a9759675b4756175a1b461a4b0a4a1949574a95497838073985398425471b3714051a1b064a042a0712092ba63a7b4975497a38792b640a684a574a542a521a5a9759675a375b175917571b4a194a95487a286a2b0a270a2a082608254714051))).map Grid.toRows)
private def box30498_12_gram81_run32 : Option (Grid 12) := box30498_12_gram81_run32Rows.map Grid.ofRows
private theorem box30498_12_gram81_run32_eq : (box30498_12_gram81_run0.bind (run row30498Orientation.signs 32 0x432132a021803140431040baa3b943b942a9b3a792a732a7ba97b497a39792b6318696b597a574a581a521a5a9759675b4756175a1b461a4b0a4a1949574a95497838073985398425471b3714051a1b064a042a0712092ba63a7b4975497a38792b640a684a574a542a521a5a9759675a375b175917571b4a194a95487a286a2b0a270a2a082608254714051)) = box30498_12_gram81_run32 := by decide +kernel

private def box30498_12_gram81_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram81_run32.bind (run row30498Orientation.signs 32 0x432132a021803140431040baa3b943b942a9b3a792a732a7ba97b497a39792b6318696b597a574a581a521a5a9759675b4756175a1b461a4b0a4a1949574a95497838073985398425471b371))).map Grid.toRows)
private def box30498_12_gram81_run64 : Option (Grid 12) := box30498_12_gram81_run64Rows.map Grid.ofRows
private theorem box30498_12_gram81_run64_eq : (box30498_12_gram81_run32.bind (run row30498Orientation.signs 32 0x432132a021803140431040baa3b943b942a9b3a792a732a7ba97b497a39792b6318696b597a574a581a521a5a9759675b4756175a1b461a4b0a4a1949574a95497838073985398425471b371)) = box30498_12_gram81_run64 := by decide +kernel

private def box30498_12_gram81_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram81_run64.bind (run row30498Orientation.signs 6 0x432132a021803140431040ba))).map Grid.toRows)
private def box30498_12_gram81_run96 : Option (Grid 12) := box30498_12_gram81_run96Rows.map Grid.ofRows
private theorem box30498_12_gram81_run96_eq : (box30498_12_gram81_run64.bind (run row30498Orientation.signs 6 0x432132a021803140431040ba)) = box30498_12_gram81_run96 := by decide +kernel

private theorem box30498_12_gram81_run : box30498_12_gram79_right.bind (run row30498Orientation.signs 102 0x432132a021803140431040baa3b943b942a9b3a792a732a7ba97b497a39792b6318696b597a574a581a521a5a9759675b4756175a1b461a4b0a4a1949574a95497838073985398425471b3714051a1b064a042a0712092ba63a7b4975497a38792b640a684a574a542a521a5a9759675a375b175917571b4a194a95487a286a2b0a270a2a08260825471405171b02150712053a895b754b791b7b497a38742a687a574a582a521a5ba75a975b475b175a175b765b265807387a276a275a265a2b0a270a250a2a072ba625471) = box30498_12_gram81_run96 :=
  run_from_eq row30498Orientation.signs 32 70 0x432132a021803140431040baa3b943b942a9b3a792a732a7ba97b497a39792b6318696b597a574a581a521a5a9759675b4756175a1b461a4b0a4a1949574a95497838073985398425471b3714051a1b064a042a0712092ba63a7b4975497a38792b640a684a574a542a521a5a9759675a375b175917571b4a194a95487a286a2b0a270a2a08260825471405171b02150712053a895b754b791b7b497a38742a687a574a582a521a5ba75a975b475b175a175b765b265807387a276a275a265a2b0a270a250a2a072ba625471 box30498_12_gram81_run0_eq (run_from_eq row30498Orientation.signs 32 38 0x432132a021803140431040baa3b943b942a9b3a792a732a7ba97b497a39792b6318696b597a574a581a521a5a9759675b4756175a1b461a4b0a4a1949574a95497838073985398425471b3714051a1b064a042a0712092ba63a7b4975497a38792b640a684a574a542a521a5a9759675a375b175917571b4a194a95487a286a2b0a270a2a082608254714051 box30498_12_gram81_run32_eq (run_from_eq row30498Orientation.signs 32 6 0x432132a021803140431040baa3b943b942a9b3a792a732a7ba97b497a39792b6318696b597a574a581a521a5a9759675b4756175a1b461a4b0a4a1949574a95497838073985398425471b371 box30498_12_gram81_run64_eq (box30498_12_gram81_run96_eq)))

def box30498_12_gram81 : Tree 12 := .close 102 0x432132a021803140431040baa3b943b942a9b3a792a732a7ba97b497a39792b6318696b597a574a581a521a5a9759675b4756175a1b461a4b0a4a1949574a95497838073985398425471b3714051a1b064a042a0712092ba63a7b4975497a38792b640a684a574a542a521a5a9759675a375b175917571b4a194a95487a286a2b0a270a2a08260825471405171b02150712053a895b754b791b7b497a38742a687a574a582a521a5ba75a975b475b175a175b765b265807387a276a275a265a2b0a270a250a2a072ba625471
private theorem box30498_12_gram81_checked : box30498_12_gram81.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram79_right = true :=
  Tree.checkToFrom_close_eq box30498_12_gram81_run (by decide +kernel)

def box30498_12_gram79 : Tree 12 := .split 18 0x7120a1b071b0215070a250a2a082b05295b782a5ba756475b175b765b26575a265a250a2 2 10 (-84696524954227) box30498_12_gram80 box30498_12_gram81
private theorem box30498_12_gram79_checked : box30498_12_gram79.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram77_right = true :=
  Tree.checkToFrom_split_eq box30498_12_gram79_run box30498_12_gram79_left_eq box30498_12_gram79_right_eq box30498_12_gram80_checked box30498_12_gram81_checked

def box30498_12_gram77 : Tree 12 := .split 12 0x54717120215042a6647570a250a2a08282a576a265a2a072 5 10 (93163326740848) box30498_12_gram78 box30498_12_gram79
private theorem box30498_12_gram77_checked : box30498_12_gram77.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram73_right = true :=
  Tree.checkToFrom_split_eq box30498_12_gram77_run box30498_12_gram77_left_eq box30498_12_gram77_right_eq box30498_12_gram78_checked box30498_12_gram79_checked

def box30498_12_gram73 : Tree 12 := .split 4 0xb052215050a8b7a5 2 10 (-87463589881359) box30498_12_gram74 box30498_12_gram77
private theorem box30498_12_gram73_checked : box30498_12_gram73.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram67_right = true :=
  Tree.checkToFrom_split_eq box30498_12_gram73_run box30498_12_gram73_left_eq box30498_12_gram73_right_eq box30498_12_gram74_checked box30498_12_gram77_checked

def box30498_12_gram67 : Tree 12 := .split 3 0x65a775a2a072 5 10 (88724982390422) box30498_12_gram68 box30498_12_gram73
theorem box30498_12_gram67_checked : box30498_12_gram67.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram66_left = true :=
  Tree.checkToFrom_split_eq box30498_12_gram67_run box30498_12_gram67_left_eq box30498_12_gram67_right_eq box30498_12_gram68_checked box30498_12_gram73_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
