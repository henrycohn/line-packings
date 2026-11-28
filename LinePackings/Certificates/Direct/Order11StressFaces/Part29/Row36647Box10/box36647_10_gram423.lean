module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

/-! # Gram checks for row 36647 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_10_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram422_left.bind (run row36647Orientation.signs 2 0x42a6a265))).map Grid.toRows)
private def box36647_10_gram423_run0 : Option (Grid 11) := box36647_10_gram423_run0Rows.map Grid.ofRows
private theorem box36647_10_gram423_run0_eq : (box36647_10_gram422_left.bind (run row36647Orientation.signs 2 0x42a6a265)) = box36647_10_gram423_run0 := by decide +kernel

private theorem box36647_10_gram423_run : box36647_10_gram422_left.bind (run row36647Orientation.signs 2 0x42a6a265) = box36647_10_gram423_run0 :=
  box36647_10_gram423_run0_eq

private def box36647_10_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram423_run0 0 0 4 5 (61167687849076) false).map Grid.toRows)
private def box36647_10_gram423_left : Option (Grid 11) := box36647_10_gram423_leftRows.map Grid.ofRows
private theorem box36647_10_gram423_left_eq : splitChild? row36647Orientation.signs box36647_10_gram423_run0 0 0 4 5 (61167687849076) false = box36647_10_gram423_left := by decide +kernel

private def box36647_10_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram423_run0 0 0 4 5 (61167687849076) true).map Grid.toRows)
private def box36647_10_gram423_right : Option (Grid 11) := box36647_10_gram423_rightRows.map Grid.ofRows
private theorem box36647_10_gram423_right_eq : splitChild? row36647Orientation.signs box36647_10_gram423_run0 0 0 4 5 (61167687849076) true = box36647_10_gram423_right := by decide +kernel

private def box36647_10_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram423_left.bind (run row36647Orientation.signs 8 0x312032106372312032104251a051502131202154425121a66194915442659564))).map Grid.toRows)
private def box36647_10_gram424_run0 : Option (Grid 11) := box36647_10_gram424_run0Rows.map Grid.ofRows
private theorem box36647_10_gram424_run0_eq : (box36647_10_gram423_left.bind (run row36647Orientation.signs 8 0x312032106372312032104251a051502131202154425121a66194915442659564)) = box36647_10_gram424_run0 := by decide +kernel

private def box36647_10_gram424_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram424_run0.bind (run row36647Orientation.signs 8 0x312032106372312032104251a0515021))).map Grid.toRows)
private def box36647_10_gram424_run8 : Option (Grid 11) := box36647_10_gram424_run8Rows.map Grid.ofRows
private theorem box36647_10_gram424_run8_eq : (box36647_10_gram424_run0.bind (run row36647Orientation.signs 8 0x312032106372312032104251a0515021)) = box36647_10_gram424_run8 := by decide +kernel

private theorem box36647_10_gram424_run : box36647_10_gram423_left.bind (run row36647Orientation.signs 16 0x312032106372312032104251a051502131202154425121a66194915442659564) = box36647_10_gram424_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x312032106372312032104251a051502131202154425121a66194915442659564 box36647_10_gram424_run0_eq (box36647_10_gram424_run8_eq)

private def box36647_10_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram424_run8 0 0 4 6 (-186420925855644) false).map Grid.toRows)
private def box36647_10_gram424_left : Option (Grid 11) := box36647_10_gram424_leftRows.map Grid.ofRows
private theorem box36647_10_gram424_left_eq : splitChild? row36647Orientation.signs box36647_10_gram424_run8 0 0 4 6 (-186420925855644) false = box36647_10_gram424_left := by decide +kernel

private def box36647_10_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram424_run8 0 0 4 6 (-186420925855644) true).map Grid.toRows)
private def box36647_10_gram424_right : Option (Grid 11) := box36647_10_gram424_rightRows.map Grid.ofRows
private theorem box36647_10_gram424_right_eq : splitChild? row36647Orientation.signs box36647_10_gram424_run8 0 0 4 6 (-186420925855644) true = box36647_10_gram424_right := by decide +kernel

private def box36647_10_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram424_left.bind (run row36647Orientation.signs 2 0x86949864))).map Grid.toRows)
private def box36647_10_gram425_run0 : Option (Grid 11) := box36647_10_gram425_run0Rows.map Grid.ofRows
private theorem box36647_10_gram425_run0_eq : (box36647_10_gram424_left.bind (run row36647Orientation.signs 2 0x86949864)) = box36647_10_gram425_run0 := by decide +kernel

private theorem box36647_10_gram425_run : box36647_10_gram424_left.bind (run row36647Orientation.signs 2 0x86949864) = box36647_10_gram425_run0 :=
  box36647_10_gram425_run0_eq

private def box36647_10_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram425_run0 0 0 5 6 (111268983051703) false).map Grid.toRows)
private def box36647_10_gram425_left : Option (Grid 11) := box36647_10_gram425_leftRows.map Grid.ofRows
private theorem box36647_10_gram425_left_eq : splitChild? row36647Orientation.signs box36647_10_gram425_run0 0 0 5 6 (111268983051703) false = box36647_10_gram425_left := by decide +kernel

private def box36647_10_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram425_run0 0 0 5 6 (111268983051703) true).map Grid.toRows)
private def box36647_10_gram425_right : Option (Grid 11) := box36647_10_gram425_rightRows.map Grid.ofRows
private theorem box36647_10_gram425_right_eq : splitChild? row36647Orientation.signs box36647_10_gram425_run0 0 0 5 6 (111268983051703) true = box36647_10_gram425_right := by decide +kernel

private def box36647_10_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram425_left.bind (run row36647Orientation.signs 8 0x85a650218654215485a642a68654a45285a642a681a67495a465a265956461546152))).map Grid.toRows)
private def box36647_10_gram426_run0 : Option (Grid 11) := box36647_10_gram426_run0Rows.map Grid.ofRows
private theorem box36647_10_gram426_run0_eq : (box36647_10_gram425_left.bind (run row36647Orientation.signs 8 0x85a650218654215485a642a68654a45285a642a681a67495a465a265956461546152)) = box36647_10_gram426_run0 := by decide +kernel

private def box36647_10_gram426_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram426_run0.bind (run row36647Orientation.signs 8 0x85a650218654215485a642a68654a45285a6))).map Grid.toRows)
private def box36647_10_gram426_run8 : Option (Grid 11) := box36647_10_gram426_run8Rows.map Grid.ofRows
private theorem box36647_10_gram426_run8_eq : (box36647_10_gram426_run0.bind (run row36647Orientation.signs 8 0x85a650218654215485a642a68654a45285a6)) = box36647_10_gram426_run8 := by decide +kernel

private def box36647_10_gram426_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram426_run8.bind (run row36647Orientation.signs 1 0x85a6))).map Grid.toRows)
private def box36647_10_gram426_run16 : Option (Grid 11) := box36647_10_gram426_run16Rows.map Grid.ofRows
private theorem box36647_10_gram426_run16_eq : (box36647_10_gram426_run8.bind (run row36647Orientation.signs 1 0x85a6)) = box36647_10_gram426_run16 := by decide +kernel

private theorem box36647_10_gram426_run : box36647_10_gram425_left.bind (run row36647Orientation.signs 17 0x85a650218654215485a642a68654a45285a642a681a67495a465a265956461546152) = box36647_10_gram426_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x85a650218654215485a642a68654a45285a642a681a67495a465a265956461546152 box36647_10_gram426_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x85a650218654215485a642a68654a45285a6 box36647_10_gram426_run8_eq (box36647_10_gram426_run16_eq))

private def box36647_10_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram426_run16 0 0 4 5 (54905025948748) false).map Grid.toRows)
private def box36647_10_gram426_left : Option (Grid 11) := box36647_10_gram426_leftRows.map Grid.ofRows
private theorem box36647_10_gram426_left_eq : splitChild? row36647Orientation.signs box36647_10_gram426_run16 0 0 4 5 (54905025948748) false = box36647_10_gram426_left := by decide +kernel

private def box36647_10_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram426_run16 0 0 4 5 (54905025948748) true).map Grid.toRows)
private def box36647_10_gram426_right : Option (Grid 11) := box36647_10_gram426_rightRows.map Grid.ofRows
private theorem box36647_10_gram426_right_eq : splitChild? row36647Orientation.signs box36647_10_gram426_run16 0 0 4 5 (54905025948748) true = box36647_10_gram426_right := by decide +kernel

private def box36647_10_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram426_left.bind (run row36647Orientation.signs 8 0x8041814040a84075a08481547083a452874240518041a021502185a682a642a67495a465a165956486548254725481546154215442514051))).map Grid.toRows)
private def box36647_10_gram427_run0 : Option (Grid 11) := box36647_10_gram427_run0Rows.map Grid.ofRows
private theorem box36647_10_gram427_run0_eq : (box36647_10_gram426_left.bind (run row36647Orientation.signs 8 0x8041814040a84075a08481547083a452874240518041a021502185a682a642a67495a465a165956486548254725481546154215442514051)) = box36647_10_gram427_run0 := by decide +kernel

private def box36647_10_gram427_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram427_run0.bind (run row36647Orientation.signs 8 0x8041814040a84075a08481547083a452874240518041a021502185a682a642a67495a465a1659564))).map Grid.toRows)
private def box36647_10_gram427_run8 : Option (Grid 11) := box36647_10_gram427_run8Rows.map Grid.ofRows
private theorem box36647_10_gram427_run8_eq : (box36647_10_gram427_run0.bind (run row36647Orientation.signs 8 0x8041814040a84075a08481547083a452874240518041a021502185a682a642a67495a465a1659564)) = box36647_10_gram427_run8 := by decide +kernel

private def box36647_10_gram427_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram427_run8.bind (run row36647Orientation.signs 8 0x8041814040a84075a08481547083a452874240518041a021))).map Grid.toRows)
private def box36647_10_gram427_run16 : Option (Grid 11) := box36647_10_gram427_run16Rows.map Grid.ofRows
private theorem box36647_10_gram427_run16_eq : (box36647_10_gram427_run8.bind (run row36647Orientation.signs 8 0x8041814040a84075a08481547083a452874240518041a021)) = box36647_10_gram427_run16 := by decide +kernel

private def box36647_10_gram427_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram427_run16.bind (run row36647Orientation.signs 4 0x8041814040a84075))).map Grid.toRows)
private def box36647_10_gram427_run24 : Option (Grid 11) := box36647_10_gram427_run24Rows.map Grid.ofRows
private theorem box36647_10_gram427_run24_eq : (box36647_10_gram427_run16.bind (run row36647Orientation.signs 4 0x8041814040a84075)) = box36647_10_gram427_run24 := by decide +kernel

private theorem box36647_10_gram427_run : box36647_10_gram426_left.bind (run row36647Orientation.signs 28 0x8041814040a84075a08481547083a452874240518041a021502185a682a642a67495a465a165956486548254725481546154215442514051) = box36647_10_gram427_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x8041814040a84075a08481547083a452874240518041a021502185a682a642a67495a465a165956486548254725481546154215442514051 box36647_10_gram427_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x8041814040a84075a08481547083a452874240518041a021502185a682a642a67495a465a1659564 box36647_10_gram427_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x8041814040a84075a08481547083a452874240518041a021 box36647_10_gram427_run16_eq (box36647_10_gram427_run24_eq)))

def box36647_10_gram427 : Tree 11 := .close 28 0x8041814040a84075a08481547083a452874240518041a021502185a682a642a67495a465a165956486548254725481546154215442514051
private theorem box36647_10_gram427_checked : box36647_10_gram427.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram426_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram427_run (by decide +kernel)

private def box36647_10_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram426_right.bind (run row36647Orientation.signs 8 0x8041814040a8407581547083a45287428041a021502185a682a642a67495a16586a4956482547254815461542154a45242514051))).map Grid.toRows)
private def box36647_10_gram428_run0 : Option (Grid 11) := box36647_10_gram428_run0Rows.map Grid.ofRows
private theorem box36647_10_gram428_run0_eq : (box36647_10_gram426_right.bind (run row36647Orientation.signs 8 0x8041814040a8407581547083a45287428041a021502185a682a642a67495a16586a4956482547254815461542154a45242514051)) = box36647_10_gram428_run0 := by decide +kernel

private def box36647_10_gram428_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram428_run0.bind (run row36647Orientation.signs 8 0x8041814040a8407581547083a45287428041a021502185a682a642a67495a16586a49564))).map Grid.toRows)
private def box36647_10_gram428_run8 : Option (Grid 11) := box36647_10_gram428_run8Rows.map Grid.ofRows
private theorem box36647_10_gram428_run8_eq : (box36647_10_gram428_run0.bind (run row36647Orientation.signs 8 0x8041814040a8407581547083a45287428041a021502185a682a642a67495a16586a49564)) = box36647_10_gram428_run8 := by decide +kernel

private def box36647_10_gram428_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram428_run8.bind (run row36647Orientation.signs 8 0x8041814040a8407581547083a45287428041a021))).map Grid.toRows)
private def box36647_10_gram428_run16 : Option (Grid 11) := box36647_10_gram428_run16Rows.map Grid.ofRows
private theorem box36647_10_gram428_run16_eq : (box36647_10_gram428_run8.bind (run row36647Orientation.signs 8 0x8041814040a8407581547083a45287428041a021)) = box36647_10_gram428_run16 := by decide +kernel

private def box36647_10_gram428_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram428_run16.bind (run row36647Orientation.signs 2 0x80418140))).map Grid.toRows)
private def box36647_10_gram428_run24 : Option (Grid 11) := box36647_10_gram428_run24Rows.map Grid.ofRows
private theorem box36647_10_gram428_run24_eq : (box36647_10_gram428_run16.bind (run row36647Orientation.signs 2 0x80418140)) = box36647_10_gram428_run24 := by decide +kernel

private theorem box36647_10_gram428_run : box36647_10_gram426_right.bind (run row36647Orientation.signs 26 0x8041814040a8407581547083a45287428041a021502185a682a642a67495a16586a4956482547254815461542154a45242514051) = box36647_10_gram428_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x8041814040a8407581547083a45287428041a021502185a682a642a67495a16586a4956482547254815461542154a45242514051 box36647_10_gram428_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x8041814040a8407581547083a45287428041a021502185a682a642a67495a16586a49564 box36647_10_gram428_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x8041814040a8407581547083a45287428041a021 box36647_10_gram428_run16_eq (box36647_10_gram428_run24_eq)))

def box36647_10_gram428 : Tree 11 := .close 26 0x8041814040a8407581547083a45287428041a021502185a682a642a67495a16586a4956482547254815461542154a45242514051
private theorem box36647_10_gram428_checked : box36647_10_gram428.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram426_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram428_run (by decide +kernel)

def box36647_10_gram426 : Tree 11 := .split 17 0x85a650218654215485a642a68654a45285a642a681a67495a465a265956461546152 4 5 (54905025948748) box36647_10_gram427 box36647_10_gram428
private theorem box36647_10_gram426_checked : box36647_10_gram426.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram425_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram426_run box36647_10_gram426_left_eq box36647_10_gram426_right_eq box36647_10_gram427_checked box36647_10_gram428_checked

private def box36647_10_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram425_right.bind (run row36647Orientation.signs 8 0x85a686a491545021a4652165956461546152))).map Grid.toRows)
private def box36647_10_gram429_run0 : Option (Grid 11) := box36647_10_gram429_run0Rows.map Grid.ofRows
private theorem box36647_10_gram429_run0_eq : (box36647_10_gram425_right.bind (run row36647Orientation.signs 8 0x85a686a491545021a4652165956461546152)) = box36647_10_gram429_run0 := by decide +kernel

private def box36647_10_gram429_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram429_run0.bind (run row36647Orientation.signs 1 0x85a6))).map Grid.toRows)
private def box36647_10_gram429_run8 : Option (Grid 11) := box36647_10_gram429_run8Rows.map Grid.ofRows
private theorem box36647_10_gram429_run8_eq : (box36647_10_gram429_run0.bind (run row36647Orientation.signs 1 0x85a6)) = box36647_10_gram429_run8 := by decide +kernel

private theorem box36647_10_gram429_run : box36647_10_gram425_right.bind (run row36647Orientation.signs 9 0x85a686a491545021a4652165956461546152) = box36647_10_gram429_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x85a686a491545021a4652165956461546152 box36647_10_gram429_run0_eq (box36647_10_gram429_run8_eq)

private def box36647_10_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram429_run8 0 0 5 6 (117531644952031) false).map Grid.toRows)
private def box36647_10_gram429_left : Option (Grid 11) := box36647_10_gram429_leftRows.map Grid.ofRows
private theorem box36647_10_gram429_left_eq : splitChild? row36647Orientation.signs box36647_10_gram429_run8 0 0 5 6 (117531644952031) false = box36647_10_gram429_left := by decide +kernel

private def box36647_10_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram429_run8 0 0 5 6 (117531644952031) true).map Grid.toRows)
private def box36647_10_gram429_right : Option (Grid 11) := box36647_10_gram429_rightRows.map Grid.ofRows
private theorem box36647_10_gram429_right_eq : splitChild? row36647Orientation.signs box36647_10_gram429_run8 0 0 5 6 (117531644952031) true = box36647_10_gram429_right := by decide +kernel

private def box36647_10_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram429_left.bind (run row36647Orientation.signs 8 0x807380728742873270617651827032708730712082a942a6927672a598547083a45260528742a79176917061506176518041821081a985a642a6806586a49854725491547154a4526052a96150614051502185a642a67495a465a265a1657165216595648654615461526052))).map Grid.toRows)
private def box36647_10_gram430_run0 : Option (Grid 11) := box36647_10_gram430_run0Rows.map Grid.ofRows
private theorem box36647_10_gram430_run0_eq : (box36647_10_gram429_left.bind (run row36647Orientation.signs 8 0x807380728742873270617651827032708730712082a942a6927672a598547083a45260528742a79176917061506176518041821081a985a642a6806586a49854725491547154a4526052a96150614051502185a642a67495a465a265a1657165216595648654615461526052)) = box36647_10_gram430_run0 := by decide +kernel

private def box36647_10_gram430_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram430_run0.bind (run row36647Orientation.signs 8 0x807380728742873270617651827032708730712082a942a6927672a598547083a45260528742a79176917061506176518041821081a985a642a6806586a49854725491547154a4526052a96150614051502185a642a67495a465a265))).map Grid.toRows)
private def box36647_10_gram430_run8 : Option (Grid 11) := box36647_10_gram430_run8Rows.map Grid.ofRows
private theorem box36647_10_gram430_run8_eq : (box36647_10_gram430_run0.bind (run row36647Orientation.signs 8 0x807380728742873270617651827032708730712082a942a6927672a598547083a45260528742a79176917061506176518041821081a985a642a6806586a49854725491547154a4526052a96150614051502185a642a67495a465a265)) = box36647_10_gram430_run8 := by decide +kernel

private def box36647_10_gram430_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram430_run8.bind (run row36647Orientation.signs 8 0x807380728742873270617651827032708730712082a942a6927672a598547083a45260528742a79176917061506176518041821081a985a642a6806586a49854725491547154a4526052a961))).map Grid.toRows)
private def box36647_10_gram430_run16 : Option (Grid 11) := box36647_10_gram430_run16Rows.map Grid.ofRows
private theorem box36647_10_gram430_run16_eq : (box36647_10_gram430_run8.bind (run row36647Orientation.signs 8 0x807380728742873270617651827032708730712082a942a6927672a598547083a45260528742a79176917061506176518041821081a985a642a6806586a49854725491547154a4526052a961)) = box36647_10_gram430_run16 := by decide +kernel

private def box36647_10_gram430_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram430_run16.bind (run row36647Orientation.signs 8 0x807380728742873270617651827032708730712082a942a6927672a598547083a45260528742a79176917061506176518041821081a985a642a68065))).map Grid.toRows)
private def box36647_10_gram430_run24 : Option (Grid 11) := box36647_10_gram430_run24Rows.map Grid.ofRows
private theorem box36647_10_gram430_run24_eq : (box36647_10_gram430_run16.bind (run row36647Orientation.signs 8 0x807380728742873270617651827032708730712082a942a6927672a598547083a45260528742a79176917061506176518041821081a985a642a68065)) = box36647_10_gram430_run24 := by decide +kernel

private def box36647_10_gram430_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram430_run24.bind (run row36647Orientation.signs 8 0x807380728742873270617651827032708730712082a942a6927672a598547083a45260528742a79176917061))).map Grid.toRows)
private def box36647_10_gram430_run32 : Option (Grid 11) := box36647_10_gram430_run32Rows.map Grid.ofRows
private theorem box36647_10_gram430_run32_eq : (box36647_10_gram430_run24.bind (run row36647Orientation.signs 8 0x807380728742873270617651827032708730712082a942a6927672a598547083a45260528742a79176917061)) = box36647_10_gram430_run32 := by decide +kernel

private def box36647_10_gram430_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram430_run32.bind (run row36647Orientation.signs 8 0x807380728742873270617651827032708730712082a942a6927672a5))).map Grid.toRows)
private def box36647_10_gram430_run40 : Option (Grid 11) := box36647_10_gram430_run40Rows.map Grid.ofRows
private theorem box36647_10_gram430_run40_eq : (box36647_10_gram430_run32.bind (run row36647Orientation.signs 8 0x807380728742873270617651827032708730712082a942a6927672a5)) = box36647_10_gram430_run40 := by decide +kernel

private def box36647_10_gram430_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram430_run40.bind (run row36647Orientation.signs 6 0x807380728742873270617651))).map Grid.toRows)
private def box36647_10_gram430_run48 : Option (Grid 11) := box36647_10_gram430_run48Rows.map Grid.ofRows
private theorem box36647_10_gram430_run48_eq : (box36647_10_gram430_run40.bind (run row36647Orientation.signs 6 0x807380728742873270617651)) = box36647_10_gram430_run48 := by decide +kernel

private theorem box36647_10_gram430_run : box36647_10_gram429_left.bind (run row36647Orientation.signs 54 0x807380728742873270617651827032708730712082a942a6927672a598547083a45260528742a79176917061506176518041821081a985a642a6806586a49854725491547154a4526052a96150614051502185a642a67495a465a265a1657165216595648654615461526052) = box36647_10_gram430_run48 :=
  run_from_eq row36647Orientation.signs 8 46 0x807380728742873270617651827032708730712082a942a6927672a598547083a45260528742a79176917061506176518041821081a985a642a6806586a49854725491547154a4526052a96150614051502185a642a67495a465a265a1657165216595648654615461526052 box36647_10_gram430_run0_eq (run_from_eq row36647Orientation.signs 8 38 0x807380728742873270617651827032708730712082a942a6927672a598547083a45260528742a79176917061506176518041821081a985a642a6806586a49854725491547154a4526052a96150614051502185a642a67495a465a265 box36647_10_gram430_run8_eq (run_from_eq row36647Orientation.signs 8 30 0x807380728742873270617651827032708730712082a942a6927672a598547083a45260528742a79176917061506176518041821081a985a642a6806586a49854725491547154a4526052a961 box36647_10_gram430_run16_eq (run_from_eq row36647Orientation.signs 8 22 0x807380728742873270617651827032708730712082a942a6927672a598547083a45260528742a79176917061506176518041821081a985a642a68065 box36647_10_gram430_run24_eq (run_from_eq row36647Orientation.signs 8 14 0x807380728742873270617651827032708730712082a942a6927672a598547083a45260528742a79176917061 box36647_10_gram430_run32_eq (run_from_eq row36647Orientation.signs 8 6 0x807380728742873270617651827032708730712082a942a6927672a5 box36647_10_gram430_run40_eq (box36647_10_gram430_run48_eq))))))

def box36647_10_gram430 : Tree 11 := .close 54 0x807380728742873270617651827032708730712082a942a6927672a598547083a45260528742a79176917061506176518041821081a985a642a6806586a49854725491547154a4526052a96150614051502185a642a67495a465a265a1657165216595648654615461526052
private theorem box36647_10_gram430_checked : box36647_10_gram430.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram429_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram430_run (by decide +kernel)

private def box36647_10_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram429_right.bind (run row36647Orientation.signs 8 0xa120a083a342804181a943a8a342a961a3614051a02143a842a6a465a265a1652165635461546152))).map Grid.toRows)
private def box36647_10_gram431_run0 : Option (Grid 11) := box36647_10_gram431_run0Rows.map Grid.ofRows
private theorem box36647_10_gram431_run0_eq : (box36647_10_gram429_right.bind (run row36647Orientation.signs 8 0xa120a083a342804181a943a8a342a961a3614051a02143a842a6a465a265a1652165635461546152)) = box36647_10_gram431_run0 := by decide +kernel

private def box36647_10_gram431_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram431_run0.bind (run row36647Orientation.signs 8 0xa120a083a342804181a943a8a342a961a3614051a02143a8))).map Grid.toRows)
private def box36647_10_gram431_run8 : Option (Grid 11) := box36647_10_gram431_run8Rows.map Grid.ofRows
private theorem box36647_10_gram431_run8_eq : (box36647_10_gram431_run0.bind (run row36647Orientation.signs 8 0xa120a083a342804181a943a8a342a961a3614051a02143a8)) = box36647_10_gram431_run8 := by decide +kernel

private def box36647_10_gram431_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram431_run8.bind (run row36647Orientation.signs 4 0xa120a083a3428041))).map Grid.toRows)
private def box36647_10_gram431_run16 : Option (Grid 11) := box36647_10_gram431_run16Rows.map Grid.ofRows
private theorem box36647_10_gram431_run16_eq : (box36647_10_gram431_run8.bind (run row36647Orientation.signs 4 0xa120a083a3428041)) = box36647_10_gram431_run16 := by decide +kernel

private theorem box36647_10_gram431_run : box36647_10_gram429_right.bind (run row36647Orientation.signs 20 0xa120a083a342804181a943a8a342a961a3614051a02143a842a6a465a265a1652165635461546152) = box36647_10_gram431_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0xa120a083a342804181a943a8a342a961a3614051a02143a842a6a465a265a1652165635461546152 box36647_10_gram431_run0_eq (run_from_eq row36647Orientation.signs 8 4 0xa120a083a342804181a943a8a342a961a3614051a02143a8 box36647_10_gram431_run8_eq (box36647_10_gram431_run16_eq))

def box36647_10_gram431 : Tree 11 := .close 20 0xa120a083a342804181a943a8a342a961a3614051a02143a842a6a465a265a1652165635461546152
private theorem box36647_10_gram431_checked : box36647_10_gram431.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram429_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram431_run (by decide +kernel)

def box36647_10_gram429 : Tree 11 := .split 9 0x85a686a491545021a4652165956461546152 5 6 (117531644952031) box36647_10_gram430 box36647_10_gram431
private theorem box36647_10_gram429_checked : box36647_10_gram429.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram425_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram429_run box36647_10_gram429_left_eq box36647_10_gram429_right_eq box36647_10_gram430_checked box36647_10_gram431_checked

def box36647_10_gram425 : Tree 11 := .split 2 0x86949864 5 6 (111268983051703) box36647_10_gram426 box36647_10_gram429
private theorem box36647_10_gram425_checked : box36647_10_gram425.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram424_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram425_run box36647_10_gram425_left_eq box36647_10_gram425_right_eq box36647_10_gram426_checked box36647_10_gram429_checked

private def box36647_10_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram424_right.bind (run row36647Orientation.signs 6 0x654161546152654242a6a465))).map Grid.toRows)
private def box36647_10_gram432_run0 : Option (Grid 11) := box36647_10_gram432_run0Rows.map Grid.ofRows
private theorem box36647_10_gram432_run0_eq : (box36647_10_gram424_right.bind (run row36647Orientation.signs 6 0x654161546152654242a6a465)) = box36647_10_gram432_run0 := by decide +kernel

private theorem box36647_10_gram432_run : box36647_10_gram424_right.bind (run row36647Orientation.signs 6 0x654161546152654242a6a465) = box36647_10_gram432_run0 :=
  box36647_10_gram432_run0_eq

def box36647_10_gram432 : Tree 11 := .close 6 0x654161546152654242a6a465
private theorem box36647_10_gram432_checked : box36647_10_gram432.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram424_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram432_run (by decide +kernel)

def box36647_10_gram424 : Tree 11 := .split 16 0x312032106372312032104251a051502131202154425121a66194915442659564 4 6 (-186420925855644) box36647_10_gram425 box36647_10_gram432
private theorem box36647_10_gram424_checked : box36647_10_gram424.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram423_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram424_run box36647_10_gram424_left_eq box36647_10_gram424_right_eq box36647_10_gram425_checked box36647_10_gram432_checked

private def box36647_10_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram423_right.bind (run row36647Orientation.signs 2 0x91549564))).map Grid.toRows)
private def box36647_10_gram433_run0 : Option (Grid 11) := box36647_10_gram433_run0Rows.map Grid.ofRows
private theorem box36647_10_gram433_run0_eq : (box36647_10_gram423_right.bind (run row36647Orientation.signs 2 0x91549564)) = box36647_10_gram433_run0 := by decide +kernel

private theorem box36647_10_gram433_run : box36647_10_gram423_right.bind (run row36647Orientation.signs 2 0x91549564) = box36647_10_gram433_run0 :=
  box36647_10_gram433_run0_eq

private def box36647_10_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram433_run0 0 0 4 6 (-186420925855644) false).map Grid.toRows)
private def box36647_10_gram433_left : Option (Grid 11) := box36647_10_gram433_leftRows.map Grid.ofRows
private theorem box36647_10_gram433_left_eq : splitChild? row36647Orientation.signs box36647_10_gram433_run0 0 0 4 6 (-186420925855644) false = box36647_10_gram433_left := by decide +kernel

private def box36647_10_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram433_run0 0 0 4 6 (-186420925855644) true).map Grid.toRows)
private def box36647_10_gram433_right : Option (Grid 11) := box36647_10_gram433_rightRows.map Grid.ofRows
private theorem box36647_10_gram433_right_eq : splitChild? row36647Orientation.signs box36647_10_gram433_run0 0 0 4 6 (-186420925855644) true = box36647_10_gram433_right := by decide +kernel

private def box36647_10_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram433_left.bind (run row36647Orientation.signs 8 0x3120321031206372a0525061615421546152425142a621a6a465619498649154a4969564))).map Grid.toRows)
private def box36647_10_gram434_run0 : Option (Grid 11) := box36647_10_gram434_run0Rows.map Grid.ofRows
private theorem box36647_10_gram434_run0_eq : (box36647_10_gram433_left.bind (run row36647Orientation.signs 8 0x3120321031206372a0525061615421546152425142a621a6a465619498649154a4969564)) = box36647_10_gram434_run0 := by decide +kernel

private def box36647_10_gram434_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram434_run0.bind (run row36647Orientation.signs 8 0x3120321031206372a05250616154215461524251))).map Grid.toRows)
private def box36647_10_gram434_run8 : Option (Grid 11) := box36647_10_gram434_run8Rows.map Grid.ofRows
private theorem box36647_10_gram434_run8_eq : (box36647_10_gram434_run0.bind (run row36647Orientation.signs 8 0x3120321031206372a05250616154215461524251)) = box36647_10_gram434_run8 := by decide +kernel

private def box36647_10_gram434_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram434_run8.bind (run row36647Orientation.signs 2 0x31203210))).map Grid.toRows)
private def box36647_10_gram434_run16 : Option (Grid 11) := box36647_10_gram434_run16Rows.map Grid.ofRows
private theorem box36647_10_gram434_run16_eq : (box36647_10_gram434_run8.bind (run row36647Orientation.signs 2 0x31203210)) = box36647_10_gram434_run16 := by decide +kernel

private theorem box36647_10_gram434_run : box36647_10_gram433_left.bind (run row36647Orientation.signs 18 0x3120321031206372a0525061615421546152425142a621a6a465619498649154a4969564) = box36647_10_gram434_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x3120321031206372a0525061615421546152425142a621a6a465619498649154a4969564 box36647_10_gram434_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x3120321031206372a05250616154215461524251 box36647_10_gram434_run8_eq (box36647_10_gram434_run16_eq))

private def box36647_10_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram434_run16 0 0 5 6 (111268983051703) false).map Grid.toRows)
private def box36647_10_gram434_left : Option (Grid 11) := box36647_10_gram434_leftRows.map Grid.ofRows
private theorem box36647_10_gram434_left_eq : splitChild? row36647Orientation.signs box36647_10_gram434_run16 0 0 5 6 (111268983051703) false = box36647_10_gram434_left := by decide +kernel

private def box36647_10_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram434_run16 0 0 5 6 (111268983051703) true).map Grid.toRows)
private def box36647_10_gram434_right : Option (Grid 11) := box36647_10_gram434_rightRows.map Grid.ofRows
private theorem box36647_10_gram434_right_eq : splitChild? row36647Orientation.signs box36647_10_gram434_run16 0 0 5 6 (111268983051703) true = box36647_10_gram434_right := by decide +kernel

private def box36647_10_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram434_left.bind (run row36647Orientation.signs 8 0x3297927672a59375a76576949354315474925342743243a85397a3429342324043a8a34243a8a361637272a5a7917691715474924051927672a5a7917691506171547492927672a5a4526052a79176917651502142a6915471542154a452a96142a67495a465a265a16571659564615461523210))).map Grid.toRows)
private def box36647_10_gram435_run0 : Option (Grid 11) := box36647_10_gram435_run0Rows.map Grid.ofRows
private theorem box36647_10_gram435_run0_eq : (box36647_10_gram434_left.bind (run row36647Orientation.signs 8 0x3297927672a59375a76576949354315474925342743243a85397a3429342324043a8a34243a8a361637272a5a7917691715474924051927672a5a7917691506171547492927672a5a4526052a79176917651502142a6915471542154a452a96142a67495a465a265a16571659564615461523210)) = box36647_10_gram435_run0 := by decide +kernel

private def box36647_10_gram435_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram435_run0.bind (run row36647Orientation.signs 8 0x3297927672a59375a76576949354315474925342743243a85397a3429342324043a8a34243a8a361637272a5a7917691715474924051927672a5a7917691506171547492927672a5a4526052a79176917651502142a6915471542154a452a96142a67495))).map Grid.toRows)
private def box36647_10_gram435_run8 : Option (Grid 11) := box36647_10_gram435_run8Rows.map Grid.ofRows
private theorem box36647_10_gram435_run8_eq : (box36647_10_gram435_run0.bind (run row36647Orientation.signs 8 0x3297927672a59375a76576949354315474925342743243a85397a3429342324043a8a34243a8a361637272a5a7917691715474924051927672a5a7917691506171547492927672a5a4526052a79176917651502142a6915471542154a452a96142a67495)) = box36647_10_gram435_run8 := by decide +kernel

private def box36647_10_gram435_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram435_run8.bind (run row36647Orientation.signs 8 0x3297927672a59375a76576949354315474925342743243a85397a3429342324043a8a34243a8a361637272a5a7917691715474924051927672a5a7917691506171547492927672a5a4526052a791769176515021))).map Grid.toRows)
private def box36647_10_gram435_run16 : Option (Grid 11) := box36647_10_gram435_run16Rows.map Grid.ofRows
private theorem box36647_10_gram435_run16_eq : (box36647_10_gram435_run8.bind (run row36647Orientation.signs 8 0x3297927672a59375a76576949354315474925342743243a85397a3429342324043a8a34243a8a361637272a5a7917691715474924051927672a5a7917691506171547492927672a5a4526052a791769176515021)) = box36647_10_gram435_run16 := by decide +kernel

private def box36647_10_gram435_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram435_run16.bind (run row36647Orientation.signs 8 0x3297927672a59375a76576949354315474925342743243a85397a3429342324043a8a34243a8a361637272a5a7917691715474924051927672a5a7917691506171547492))).map Grid.toRows)
private def box36647_10_gram435_run24 : Option (Grid 11) := box36647_10_gram435_run24Rows.map Grid.ofRows
private theorem box36647_10_gram435_run24_eq : (box36647_10_gram435_run16.bind (run row36647Orientation.signs 8 0x3297927672a59375a76576949354315474925342743243a85397a3429342324043a8a34243a8a361637272a5a7917691715474924051927672a5a7917691506171547492)) = box36647_10_gram435_run24 := by decide +kernel

private def box36647_10_gram435_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram435_run24.bind (run row36647Orientation.signs 8 0x3297927672a59375a76576949354315474925342743243a85397a3429342324043a8a34243a8a361637272a5a791769171547492))).map Grid.toRows)
private def box36647_10_gram435_run32 : Option (Grid 11) := box36647_10_gram435_run32Rows.map Grid.ofRows
private theorem box36647_10_gram435_run32_eq : (box36647_10_gram435_run24.bind (run row36647Orientation.signs 8 0x3297927672a59375a76576949354315474925342743243a85397a3429342324043a8a34243a8a361637272a5a791769171547492)) = box36647_10_gram435_run32 := by decide +kernel

private def box36647_10_gram435_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram435_run32.bind (run row36647Orientation.signs 8 0x3297927672a59375a76576949354315474925342743243a85397a3429342324043a8a342))).map Grid.toRows)
private def box36647_10_gram435_run40 : Option (Grid 11) := box36647_10_gram435_run40Rows.map Grid.ofRows
private theorem box36647_10_gram435_run40_eq : (box36647_10_gram435_run32.bind (run row36647Orientation.signs 8 0x3297927672a59375a76576949354315474925342743243a85397a3429342324043a8a342)) = box36647_10_gram435_run40 := by decide +kernel

private def box36647_10_gram435_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram435_run40.bind (run row36647Orientation.signs 8 0x3297927672a59375a76576949354315474925342))).map Grid.toRows)
private def box36647_10_gram435_run48 : Option (Grid 11) := box36647_10_gram435_run48Rows.map Grid.ofRows
private theorem box36647_10_gram435_run48_eq : (box36647_10_gram435_run40.bind (run row36647Orientation.signs 8 0x3297927672a59375a76576949354315474925342)) = box36647_10_gram435_run48 := by decide +kernel

private def box36647_10_gram435_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram435_run48.bind (run row36647Orientation.signs 2 0x32979276))).map Grid.toRows)
private def box36647_10_gram435_run56 : Option (Grid 11) := box36647_10_gram435_run56Rows.map Grid.ofRows
private theorem box36647_10_gram435_run56_eq : (box36647_10_gram435_run48.bind (run row36647Orientation.signs 2 0x32979276)) = box36647_10_gram435_run56 := by decide +kernel

private theorem box36647_10_gram435_run : box36647_10_gram434_left.bind (run row36647Orientation.signs 58 0x3297927672a59375a76576949354315474925342743243a85397a3429342324043a8a34243a8a361637272a5a7917691715474924051927672a5a7917691506171547492927672a5a4526052a79176917651502142a6915471542154a452a96142a67495a465a265a16571659564615461523210) = box36647_10_gram435_run56 :=
  run_from_eq row36647Orientation.signs 8 50 0x3297927672a59375a76576949354315474925342743243a85397a3429342324043a8a34243a8a361637272a5a7917691715474924051927672a5a7917691506171547492927672a5a4526052a79176917651502142a6915471542154a452a96142a67495a465a265a16571659564615461523210 box36647_10_gram435_run0_eq (run_from_eq row36647Orientation.signs 8 42 0x3297927672a59375a76576949354315474925342743243a85397a3429342324043a8a34243a8a361637272a5a7917691715474924051927672a5a7917691506171547492927672a5a4526052a79176917651502142a6915471542154a452a96142a67495 box36647_10_gram435_run8_eq (run_from_eq row36647Orientation.signs 8 34 0x3297927672a59375a76576949354315474925342743243a85397a3429342324043a8a34243a8a361637272a5a7917691715474924051927672a5a7917691506171547492927672a5a4526052a791769176515021 box36647_10_gram435_run16_eq (run_from_eq row36647Orientation.signs 8 26 0x3297927672a59375a76576949354315474925342743243a85397a3429342324043a8a34243a8a361637272a5a7917691715474924051927672a5a7917691506171547492 box36647_10_gram435_run24_eq (run_from_eq row36647Orientation.signs 8 18 0x3297927672a59375a76576949354315474925342743243a85397a3429342324043a8a34243a8a361637272a5a791769171547492 box36647_10_gram435_run32_eq (run_from_eq row36647Orientation.signs 8 10 0x3297927672a59375a76576949354315474925342743243a85397a3429342324043a8a342 box36647_10_gram435_run40_eq (run_from_eq row36647Orientation.signs 8 2 0x3297927672a59375a76576949354315474925342 box36647_10_gram435_run48_eq (box36647_10_gram435_run56_eq)))))))

private def box36647_10_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram435_run56 0 0 4 5 (67430349749404) false).map Grid.toRows)
private def box36647_10_gram435_left : Option (Grid 11) := box36647_10_gram435_leftRows.map Grid.ofRows
private theorem box36647_10_gram435_left_eq : splitChild? row36647Orientation.signs box36647_10_gram435_run56 0 0 4 5 (67430349749404) false = box36647_10_gram435_left := by decide +kernel

private def box36647_10_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram435_run56 0 0 4 5 (67430349749404) true).map Grid.toRows)
private def box36647_10_gram435_right : Option (Grid 11) := box36647_10_gram435_rightRows.map Grid.ofRows
private theorem box36647_10_gram435_right_eq : splitChild? row36647Orientation.signs box36647_10_gram435_run56 0 0 4 5 (67430349749404) true = box36647_10_gram435_right := by decide +kernel

private def box36647_10_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram435_left.bind (run row36647Orientation.signs 1 0x3210))).map Grid.toRows)
private def box36647_10_gram436_run0 : Option (Grid 11) := box36647_10_gram436_run0Rows.map Grid.ofRows
private theorem box36647_10_gram436_run0_eq : (box36647_10_gram435_left.bind (run row36647Orientation.signs 1 0x3210)) = box36647_10_gram436_run0 := by decide +kernel

private theorem box36647_10_gram436_run : box36647_10_gram435_left.bind (run row36647Orientation.signs 1 0x3210) = box36647_10_gram436_run0 :=
  box36647_10_gram436_run0_eq

def box36647_10_gram436 : Tree 11 := .close 1 0x3210
private theorem box36647_10_gram436_checked : box36647_10_gram436.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram435_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram436_run (by decide +kernel)

private def box36647_10_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram435_right.bind (run row36647Orientation.signs 1 0x3210))).map Grid.toRows)
private def box36647_10_gram437_run0 : Option (Grid 11) := box36647_10_gram437_run0Rows.map Grid.ofRows
private theorem box36647_10_gram437_run0_eq : (box36647_10_gram435_right.bind (run row36647Orientation.signs 1 0x3210)) = box36647_10_gram437_run0 := by decide +kernel

private theorem box36647_10_gram437_run : box36647_10_gram435_right.bind (run row36647Orientation.signs 1 0x3210) = box36647_10_gram437_run0 :=
  box36647_10_gram437_run0_eq

def box36647_10_gram437 : Tree 11 := .close 1 0x3210
private theorem box36647_10_gram437_checked : box36647_10_gram437.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram435_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram437_run (by decide +kernel)

def box36647_10_gram435 : Tree 11 := .split 58 0x3297927672a59375a76576949354315474925342743243a85397a3429342324043a8a34243a8a361637272a5a7917691715474924051927672a5a7917691506171547492927672a5a4526052a79176917651502142a6915471542154a452a96142a67495a465a265a16571659564615461523210 4 5 (67430349749404) box36647_10_gram436 box36647_10_gram437
private theorem box36647_10_gram435_checked : box36647_10_gram435.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram434_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram435_run box36647_10_gram435_left_eq box36647_10_gram435_right_eq box36647_10_gram436_checked box36647_10_gram437_checked

private def box36647_10_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram434_right.bind (run row36647Orientation.signs 8 0x85a998546052a961506185a991546052a961506185a682a6a265a165956461546152))).map Grid.toRows)
private def box36647_10_gram438_run0 : Option (Grid 11) := box36647_10_gram438_run0Rows.map Grid.ofRows
private theorem box36647_10_gram438_run0_eq : (box36647_10_gram434_right.bind (run row36647Orientation.signs 8 0x85a998546052a961506185a991546052a961506185a682a6a265a165956461546152)) = box36647_10_gram438_run0 := by decide +kernel

private def box36647_10_gram438_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram438_run0.bind (run row36647Orientation.signs 8 0x85a998546052a961506185a991546052a961))).map Grid.toRows)
private def box36647_10_gram438_run8 : Option (Grid 11) := box36647_10_gram438_run8Rows.map Grid.ofRows
private theorem box36647_10_gram438_run8_eq : (box36647_10_gram438_run0.bind (run row36647Orientation.signs 8 0x85a998546052a961506185a991546052a961)) = box36647_10_gram438_run8 := by decide +kernel

private def box36647_10_gram438_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram438_run8.bind (run row36647Orientation.signs 1 0x85a9))).map Grid.toRows)
private def box36647_10_gram438_run16 : Option (Grid 11) := box36647_10_gram438_run16Rows.map Grid.ofRows
private theorem box36647_10_gram438_run16_eq : (box36647_10_gram438_run8.bind (run row36647Orientation.signs 1 0x85a9)) = box36647_10_gram438_run16 := by decide +kernel

private theorem box36647_10_gram438_run : box36647_10_gram434_right.bind (run row36647Orientation.signs 17 0x85a998546052a961506185a991546052a961506185a682a6a265a165956461546152) = box36647_10_gram438_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x85a998546052a961506185a991546052a961506185a682a6a265a165956461546152 box36647_10_gram438_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x85a998546052a961506185a991546052a961 box36647_10_gram438_run8_eq (box36647_10_gram438_run16_eq))

private def box36647_10_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram438_run16 0 0 4 5 (67430349749404) false).map Grid.toRows)
private def box36647_10_gram438_left : Option (Grid 11) := box36647_10_gram438_leftRows.map Grid.ofRows
private theorem box36647_10_gram438_left_eq : splitChild? row36647Orientation.signs box36647_10_gram438_run16 0 0 4 5 (67430349749404) false = box36647_10_gram438_left := by decide +kernel

private def box36647_10_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram438_run16 0 0 4 5 (67430349749404) true).map Grid.toRows)
private def box36647_10_gram438_right : Option (Grid 11) := box36647_10_gram438_rightRows.map Grid.ofRows
private theorem box36647_10_gram438_right_eq : splitChild? row36647Orientation.signs box36647_10_gram438_run16 0 0 4 5 (67430349749404) true = box36647_10_gram438_right := by decide +kernel

private def box36647_10_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram438_left.bind (run row36647Orientation.signs 8 0x9372324093a843a840a8927672a540859854a342a791a0215021324043a84085a084715421548054a4524081a961a3615061765140518041502185a981a942a67495a465a1652165956498546354915461544051))).map Grid.toRows)
private def box36647_10_gram439_run0 : Option (Grid 11) := box36647_10_gram439_run0Rows.map Grid.ofRows
private theorem box36647_10_gram439_run0_eq : (box36647_10_gram438_left.bind (run row36647Orientation.signs 8 0x9372324093a843a840a8927672a540859854a342a791a0215021324043a84085a084715421548054a4524081a961a3615061765140518041502185a981a942a67495a465a1652165956498546354915461544051)) = box36647_10_gram439_run0 := by decide +kernel

private def box36647_10_gram439_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram439_run0.bind (run row36647Orientation.signs 8 0x9372324093a843a840a8927672a540859854a342a791a0215021324043a84085a084715421548054a4524081a961a3615061765140518041502185a981a942a67495a465))).map Grid.toRows)
private def box36647_10_gram439_run8 : Option (Grid 11) := box36647_10_gram439_run8Rows.map Grid.ofRows
private theorem box36647_10_gram439_run8_eq : (box36647_10_gram439_run0.bind (run row36647Orientation.signs 8 0x9372324093a843a840a8927672a540859854a342a791a0215021324043a84085a084715421548054a4524081a961a3615061765140518041502185a981a942a67495a465)) = box36647_10_gram439_run8 := by decide +kernel

private def box36647_10_gram439_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram439_run8.bind (run row36647Orientation.signs 8 0x9372324093a843a840a8927672a540859854a342a791a0215021324043a84085a084715421548054a4524081a961a36150617651))).map Grid.toRows)
private def box36647_10_gram439_run16 : Option (Grid 11) := box36647_10_gram439_run16Rows.map Grid.ofRows
private theorem box36647_10_gram439_run16_eq : (box36647_10_gram439_run8.bind (run row36647Orientation.signs 8 0x9372324093a843a840a8927672a540859854a342a791a0215021324043a84085a084715421548054a4524081a961a36150617651)) = box36647_10_gram439_run16 := by decide +kernel

private def box36647_10_gram439_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram439_run16.bind (run row36647Orientation.signs 8 0x9372324093a843a840a8927672a540859854a342a791a0215021324043a84085a0847154))).map Grid.toRows)
private def box36647_10_gram439_run24 : Option (Grid 11) := box36647_10_gram439_run24Rows.map Grid.ofRows
private theorem box36647_10_gram439_run24_eq : (box36647_10_gram439_run16.bind (run row36647Orientation.signs 8 0x9372324093a843a840a8927672a540859854a342a791a0215021324043a84085a0847154)) = box36647_10_gram439_run24 := by decide +kernel

private def box36647_10_gram439_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram439_run24.bind (run row36647Orientation.signs 8 0x9372324093a843a840a8927672a540859854a342))).map Grid.toRows)
private def box36647_10_gram439_run32 : Option (Grid 11) := box36647_10_gram439_run32Rows.map Grid.ofRows
private theorem box36647_10_gram439_run32_eq : (box36647_10_gram439_run24.bind (run row36647Orientation.signs 8 0x9372324093a843a840a8927672a540859854a342)) = box36647_10_gram439_run32 := by decide +kernel

private def box36647_10_gram439_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram439_run32.bind (run row36647Orientation.signs 2 0x93723240))).map Grid.toRows)
private def box36647_10_gram439_run40 : Option (Grid 11) := box36647_10_gram439_run40Rows.map Grid.ofRows
private theorem box36647_10_gram439_run40_eq : (box36647_10_gram439_run32.bind (run row36647Orientation.signs 2 0x93723240)) = box36647_10_gram439_run40 := by decide +kernel

private theorem box36647_10_gram439_run : box36647_10_gram438_left.bind (run row36647Orientation.signs 42 0x9372324093a843a840a8927672a540859854a342a791a0215021324043a84085a084715421548054a4524081a961a3615061765140518041502185a981a942a67495a465a1652165956498546354915461544051) = box36647_10_gram439_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x9372324093a843a840a8927672a540859854a342a791a0215021324043a84085a084715421548054a4524081a961a3615061765140518041502185a981a942a67495a465a1652165956498546354915461544051 box36647_10_gram439_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x9372324093a843a840a8927672a540859854a342a791a0215021324043a84085a084715421548054a4524081a961a3615061765140518041502185a981a942a67495a465 box36647_10_gram439_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x9372324093a843a840a8927672a540859854a342a791a0215021324043a84085a084715421548054a4524081a961a36150617651 box36647_10_gram439_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x9372324093a843a840a8927672a540859854a342a791a0215021324043a84085a0847154 box36647_10_gram439_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x9372324093a843a840a8927672a540859854a342 box36647_10_gram439_run32_eq (box36647_10_gram439_run40_eq)))))

def box36647_10_gram439 : Tree 11 := .close 42 0x9372324093a843a840a8927672a540859854a342a791a0215021324043a84085a084715421548054a4524081a961a3615061765140518041502185a981a942a67495a465a1652165956498546354915461544051
private theorem box36647_10_gram439_checked : box36647_10_gram439.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram438_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram439_run (by decide +kernel)

private def box36647_10_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram438_right.bind (run row36647Orientation.signs 8 0x32979387927672a5a785a7657694985487549573749293725342873274323240821085a981a993a843a840a85397927672a54085938498548054a08343828742a342a79176914081a96140518041a021502185a982a981a943a898549154715421547492a45292a1a961a361765185a942a67495a4657465a16595649854635482549154615442514051))).map Grid.toRows)
private def box36647_10_gram440_run0 : Option (Grid 11) := box36647_10_gram440_run0Rows.map Grid.ofRows
private theorem box36647_10_gram440_run0_eq : (box36647_10_gram438_right.bind (run row36647Orientation.signs 8 0x32979387927672a5a785a7657694985487549573749293725342873274323240821085a981a993a843a840a85397927672a54085938498548054a08343828742a342a79176914081a96140518041a021502185a982a981a943a898549154715421547492a45292a1a961a361765185a942a67495a4657465a16595649854635482549154615442514051)) = box36647_10_gram440_run0 := by decide +kernel

private def box36647_10_gram440_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram440_run0.bind (run row36647Orientation.signs 8 0x32979387927672a5a785a7657694985487549573749293725342873274323240821085a981a993a843a840a85397927672a54085938498548054a08343828742a342a79176914081a96140518041a021502185a982a981a943a898549154715421547492a45292a1a961a361765185a942a67495a4657465a165))).map Grid.toRows)
private def box36647_10_gram440_run8 : Option (Grid 11) := box36647_10_gram440_run8Rows.map Grid.ofRows
private theorem box36647_10_gram440_run8_eq : (box36647_10_gram440_run0.bind (run row36647Orientation.signs 8 0x32979387927672a5a785a7657694985487549573749293725342873274323240821085a981a993a843a840a85397927672a54085938498548054a08343828742a342a79176914081a96140518041a021502185a982a981a943a898549154715421547492a45292a1a961a361765185a942a67495a4657465a165)) = box36647_10_gram440_run8 := by decide +kernel

private def box36647_10_gram440_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram440_run8.bind (run row36647Orientation.signs 8 0x32979387927672a5a785a7657694985487549573749293725342873274323240821085a981a993a843a840a85397927672a54085938498548054a08343828742a342a79176914081a96140518041a021502185a982a981a943a898549154715421547492a45292a1a961))).map Grid.toRows)
private def box36647_10_gram440_run16 : Option (Grid 11) := box36647_10_gram440_run16Rows.map Grid.ofRows
private theorem box36647_10_gram440_run16_eq : (box36647_10_gram440_run8.bind (run row36647Orientation.signs 8 0x32979387927672a5a785a7657694985487549573749293725342873274323240821085a981a993a843a840a85397927672a54085938498548054a08343828742a342a79176914081a96140518041a021502185a982a981a943a898549154715421547492a45292a1a961)) = box36647_10_gram440_run16 := by decide +kernel

private def box36647_10_gram440_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram440_run16.bind (run row36647Orientation.signs 8 0x32979387927672a5a785a7657694985487549573749293725342873274323240821085a981a993a843a840a85397927672a54085938498548054a08343828742a342a79176914081a96140518041a021502185a982a981a943a8))).map Grid.toRows)
private def box36647_10_gram440_run24 : Option (Grid 11) := box36647_10_gram440_run24Rows.map Grid.ofRows
private theorem box36647_10_gram440_run24_eq : (box36647_10_gram440_run16.bind (run row36647Orientation.signs 8 0x32979387927672a5a785a7657694985487549573749293725342873274323240821085a981a993a843a840a85397927672a54085938498548054a08343828742a342a79176914081a96140518041a021502185a982a981a943a8)) = box36647_10_gram440_run24 := by decide +kernel

private def box36647_10_gram440_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram440_run24.bind (run row36647Orientation.signs 8 0x32979387927672a5a785a7657694985487549573749293725342873274323240821085a981a993a843a840a85397927672a54085938498548054a08343828742a342a79176914081a961))).map Grid.toRows)
private def box36647_10_gram440_run32 : Option (Grid 11) := box36647_10_gram440_run32Rows.map Grid.ofRows
private theorem box36647_10_gram440_run32_eq : (box36647_10_gram440_run24.bind (run row36647Orientation.signs 8 0x32979387927672a5a785a7657694985487549573749293725342873274323240821085a981a993a843a840a85397927672a54085938498548054a08343828742a342a79176914081a961)) = box36647_10_gram440_run32 := by decide +kernel

private def box36647_10_gram440_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram440_run32.bind (run row36647Orientation.signs 8 0x32979387927672a5a785a7657694985487549573749293725342873274323240821085a981a993a843a840a85397927672a54085938498548054))).map Grid.toRows)
private def box36647_10_gram440_run40 : Option (Grid 11) := box36647_10_gram440_run40Rows.map Grid.ofRows
private theorem box36647_10_gram440_run40_eq : (box36647_10_gram440_run32.bind (run row36647Orientation.signs 8 0x32979387927672a5a785a7657694985487549573749293725342873274323240821085a981a993a843a840a85397927672a54085938498548054)) = box36647_10_gram440_run40 := by decide +kernel

private def box36647_10_gram440_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram440_run40.bind (run row36647Orientation.signs 8 0x32979387927672a5a785a7657694985487549573749293725342873274323240821085a981a993a843a8))).map Grid.toRows)
private def box36647_10_gram440_run48 : Option (Grid 11) := box36647_10_gram440_run48Rows.map Grid.ofRows
private theorem box36647_10_gram440_run48_eq : (box36647_10_gram440_run40.bind (run row36647Orientation.signs 8 0x32979387927672a5a785a7657694985487549573749293725342873274323240821085a981a993a843a8)) = box36647_10_gram440_run48 := by decide +kernel

private def box36647_10_gram440_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram440_run48.bind (run row36647Orientation.signs 8 0x32979387927672a5a785a7657694985487549573749293725342))).map Grid.toRows)
private def box36647_10_gram440_run56 : Option (Grid 11) := box36647_10_gram440_run56Rows.map Grid.ofRows
private theorem box36647_10_gram440_run56_eq : (box36647_10_gram440_run48.bind (run row36647Orientation.signs 8 0x32979387927672a5a785a7657694985487549573749293725342)) = box36647_10_gram440_run56 := by decide +kernel

private def box36647_10_gram440_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram440_run56.bind (run row36647Orientation.signs 5 0x32979387927672a5a785))).map Grid.toRows)
private def box36647_10_gram440_run64 : Option (Grid 11) := box36647_10_gram440_run64Rows.map Grid.ofRows
private theorem box36647_10_gram440_run64_eq : (box36647_10_gram440_run56.bind (run row36647Orientation.signs 5 0x32979387927672a5a785)) = box36647_10_gram440_run64 := by decide +kernel

private theorem box36647_10_gram440_run : box36647_10_gram438_right.bind (run row36647Orientation.signs 69 0x32979387927672a5a785a7657694985487549573749293725342873274323240821085a981a993a843a840a85397927672a54085938498548054a08343828742a342a79176914081a96140518041a021502185a982a981a943a898549154715421547492a45292a1a961a361765185a942a67495a4657465a16595649854635482549154615442514051) = box36647_10_gram440_run64 :=
  run_from_eq row36647Orientation.signs 8 61 0x32979387927672a5a785a7657694985487549573749293725342873274323240821085a981a993a843a840a85397927672a54085938498548054a08343828742a342a79176914081a96140518041a021502185a982a981a943a898549154715421547492a45292a1a961a361765185a942a67495a4657465a16595649854635482549154615442514051 box36647_10_gram440_run0_eq (run_from_eq row36647Orientation.signs 8 53 0x32979387927672a5a785a7657694985487549573749293725342873274323240821085a981a993a843a840a85397927672a54085938498548054a08343828742a342a79176914081a96140518041a021502185a982a981a943a898549154715421547492a45292a1a961a361765185a942a67495a4657465a165 box36647_10_gram440_run8_eq (run_from_eq row36647Orientation.signs 8 45 0x32979387927672a5a785a7657694985487549573749293725342873274323240821085a981a993a843a840a85397927672a54085938498548054a08343828742a342a79176914081a96140518041a021502185a982a981a943a898549154715421547492a45292a1a961 box36647_10_gram440_run16_eq (run_from_eq row36647Orientation.signs 8 37 0x32979387927672a5a785a7657694985487549573749293725342873274323240821085a981a993a843a840a85397927672a54085938498548054a08343828742a342a79176914081a96140518041a021502185a982a981a943a8 box36647_10_gram440_run24_eq (run_from_eq row36647Orientation.signs 8 29 0x32979387927672a5a785a7657694985487549573749293725342873274323240821085a981a993a843a840a85397927672a54085938498548054a08343828742a342a79176914081a961 box36647_10_gram440_run32_eq (run_from_eq row36647Orientation.signs 8 21 0x32979387927672a5a785a7657694985487549573749293725342873274323240821085a981a993a843a840a85397927672a54085938498548054 box36647_10_gram440_run40_eq (run_from_eq row36647Orientation.signs 8 13 0x32979387927672a5a785a7657694985487549573749293725342873274323240821085a981a993a843a8 box36647_10_gram440_run48_eq (run_from_eq row36647Orientation.signs 8 5 0x32979387927672a5a785a7657694985487549573749293725342 box36647_10_gram440_run56_eq (box36647_10_gram440_run64_eq))))))))

def box36647_10_gram440 : Tree 11 := .close 69 0x32979387927672a5a785a7657694985487549573749293725342873274323240821085a981a993a843a840a85397927672a54085938498548054a08343828742a342a79176914081a96140518041a021502185a982a981a943a898549154715421547492a45292a1a961a361765185a942a67495a4657465a16595649854635482549154615442514051
private theorem box36647_10_gram440_checked : box36647_10_gram440.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram438_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram440_run (by decide +kernel)

def box36647_10_gram438 : Tree 11 := .split 17 0x85a998546052a961506185a991546052a961506185a682a6a265a165956461546152 4 5 (67430349749404) box36647_10_gram439 box36647_10_gram440
private theorem box36647_10_gram438_checked : box36647_10_gram438.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram434_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram438_run box36647_10_gram438_left_eq box36647_10_gram438_right_eq box36647_10_gram439_checked box36647_10_gram440_checked

def box36647_10_gram434 : Tree 11 := .split 18 0x3120321031206372a0525061615421546152425142a621a6a465619498649154a4969564 5 6 (111268983051703) box36647_10_gram435 box36647_10_gram438
private theorem box36647_10_gram434_checked : box36647_10_gram434.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram433_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram434_run box36647_10_gram434_left_eq box36647_10_gram434_right_eq box36647_10_gram435_checked box36647_10_gram438_checked

private def box36647_10_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram433_right.bind (run row36647Orientation.signs 8 0x516461545462645261526542425142a6a4652154a4526542425142a621a6a4656194))).map Grid.toRows)
private def box36647_10_gram441_run0 : Option (Grid 11) := box36647_10_gram441_run0Rows.map Grid.ofRows
private theorem box36647_10_gram441_run0_eq : (box36647_10_gram433_right.bind (run row36647Orientation.signs 8 0x516461545462645261526542425142a6a4652154a4526542425142a621a6a4656194)) = box36647_10_gram441_run0 := by decide +kernel

private def box36647_10_gram441_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram441_run0.bind (run row36647Orientation.signs 8 0x516461545462645261526542425142a6a465))).map Grid.toRows)
private def box36647_10_gram441_run8 : Option (Grid 11) := box36647_10_gram441_run8Rows.map Grid.ofRows
private theorem box36647_10_gram441_run8_eq : (box36647_10_gram441_run0.bind (run row36647Orientation.signs 8 0x516461545462645261526542425142a6a465)) = box36647_10_gram441_run8 := by decide +kernel

private def box36647_10_gram441_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram441_run8.bind (run row36647Orientation.signs 1 0x5164))).map Grid.toRows)
private def box36647_10_gram441_run16 : Option (Grid 11) := box36647_10_gram441_run16Rows.map Grid.ofRows
private theorem box36647_10_gram441_run16_eq : (box36647_10_gram441_run8.bind (run row36647Orientation.signs 1 0x5164)) = box36647_10_gram441_run16 := by decide +kernel

private theorem box36647_10_gram441_run : box36647_10_gram433_right.bind (run row36647Orientation.signs 17 0x516461545462645261526542425142a6a4652154a4526542425142a621a6a4656194) = box36647_10_gram441_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x516461545462645261526542425142a6a4652154a4526542425142a621a6a4656194 box36647_10_gram441_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x516461545462645261526542425142a6a465 box36647_10_gram441_run8_eq (box36647_10_gram441_run16_eq))

def box36647_10_gram441 : Tree 11 := .close 17 0x516461545462645261526542425142a6a4652154a4526542425142a621a6a4656194
private theorem box36647_10_gram441_checked : box36647_10_gram441.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram433_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram441_run (by decide +kernel)

def box36647_10_gram433 : Tree 11 := .split 2 0x91549564 4 6 (-186420925855644) box36647_10_gram434 box36647_10_gram441
private theorem box36647_10_gram433_checked : box36647_10_gram433.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram423_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram433_run box36647_10_gram433_left_eq box36647_10_gram433_right_eq box36647_10_gram434_checked box36647_10_gram441_checked

def box36647_10_gram423 : Tree 11 := .split 2 0x42a6a265 4 5 (61167687849076) box36647_10_gram424 box36647_10_gram433
theorem box36647_10_gram423_checked : box36647_10_gram423.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram422_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram423_run box36647_10_gram423_left_eq box36647_10_gram423_right_eq box36647_10_gram424_checked box36647_10_gram433_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
