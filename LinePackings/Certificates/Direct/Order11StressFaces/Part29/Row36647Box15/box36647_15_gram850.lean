module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

/-! # Gram checks for row 36647 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_15_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram849_left.bind (run row36647Orientation.signs 2 0x91549564))).map Grid.toRows)
private def box36647_15_gram850_run0 : Option (Grid 11) := box36647_15_gram850_run0Rows.map Grid.ofRows
private theorem box36647_15_gram850_run0_eq : (box36647_15_gram849_left.bind (run row36647Orientation.signs 2 0x91549564)) = box36647_15_gram850_run0 := by decide +kernel

private theorem box36647_15_gram850_run : box36647_15_gram849_left.bind (run row36647Orientation.signs 2 0x91549564) = box36647_15_gram850_run0 :=
  box36647_15_gram850_run0_eq

private def box36647_15_gram850_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram850_run0 0 0 4 6 (-188816934543098) false).map Grid.toRows)
private def box36647_15_gram850_left : Option (Grid 11) := box36647_15_gram850_leftRows.map Grid.ofRows
private theorem box36647_15_gram850_left_eq : splitChild? row36647Orientation.signs box36647_15_gram850_run0 0 0 4 6 (-188816934543098) false = box36647_15_gram850_left := by decide +kernel

private def box36647_15_gram850_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram850_run0 0 0 4 6 (-188816934543098) true).map Grid.toRows)
private def box36647_15_gram850_right : Option (Grid 11) := box36647_15_gram850_rightRows.map Grid.ofRows
private theorem box36647_15_gram850_right_eq : splitChild? row36647Orientation.signs box36647_15_gram850_run0 0 0 4 6 (-188816934543098) true = box36647_15_gram850_right := by decide +kernel

private def box36647_15_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram850_left.bind (run row36647Orientation.signs 8 0x21546152425142a621a6619498649154a49686949564))).map Grid.toRows)
private def box36647_15_gram851_run0 : Option (Grid 11) := box36647_15_gram851_run0Rows.map Grid.ofRows
private theorem box36647_15_gram851_run0_eq : (box36647_15_gram850_left.bind (run row36647Orientation.signs 8 0x21546152425142a621a6619498649154a49686949564)) = box36647_15_gram851_run0 := by decide +kernel

private def box36647_15_gram851_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram851_run0.bind (run row36647Orientation.signs 3 0x215461524251))).map Grid.toRows)
private def box36647_15_gram851_run8 : Option (Grid 11) := box36647_15_gram851_run8Rows.map Grid.ofRows
private theorem box36647_15_gram851_run8_eq : (box36647_15_gram851_run0.bind (run row36647Orientation.signs 3 0x215461524251)) = box36647_15_gram851_run8 := by decide +kernel

private theorem box36647_15_gram851_run : box36647_15_gram850_left.bind (run row36647Orientation.signs 11 0x21546152425142a621a6619498649154a49686949564) = box36647_15_gram851_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x21546152425142a621a6619498649154a49686949564 box36647_15_gram851_run0_eq (box36647_15_gram851_run8_eq)

private def box36647_15_gram851_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram851_run8 0 0 5 6 (115145091884018) false).map Grid.toRows)
private def box36647_15_gram851_left : Option (Grid 11) := box36647_15_gram851_leftRows.map Grid.ofRows
private theorem box36647_15_gram851_left_eq : splitChild? row36647Orientation.signs box36647_15_gram851_run8 0 0 5 6 (115145091884018) false = box36647_15_gram851_left := by decide +kernel

private def box36647_15_gram851_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram851_run8 0 0 5 6 (115145091884018) true).map Grid.toRows)
private def box36647_15_gram851_right : Option (Grid 11) := box36647_15_gram851_rightRows.map Grid.ofRows
private theorem box36647_15_gram851_right_eq : splitChild? row36647Orientation.signs box36647_15_gram851_run8 0 0 5 6 (115145091884018) true = box36647_15_gram851_right := by decide +kernel

private def box36647_15_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram851_left.bind (run row36647Orientation.signs 8 0x81a6a265a165716561546152a0525061))).map Grid.toRows)
private def box36647_15_gram852_run0 : Option (Grid 11) := box36647_15_gram852_run0Rows.map Grid.ofRows
private theorem box36647_15_gram852_run0_eq : (box36647_15_gram851_left.bind (run row36647Orientation.signs 8 0x81a6a265a165716561546152a0525061)) = box36647_15_gram852_run0 := by decide +kernel

private theorem box36647_15_gram852_run : box36647_15_gram851_left.bind (run row36647Orientation.signs 8 0x81a6a265a165716561546152a0525061) = box36647_15_gram852_run0 :=
  box36647_15_gram852_run0_eq

private def box36647_15_gram852_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram852_run0 0 0 4 5 (59891209889708) false).map Grid.toRows)
private def box36647_15_gram852_left : Option (Grid 11) := box36647_15_gram852_leftRows.map Grid.ofRows
private theorem box36647_15_gram852_left_eq : splitChild? row36647Orientation.signs box36647_15_gram852_run0 0 0 4 5 (59891209889708) false = box36647_15_gram852_left := by decide +kernel

private def box36647_15_gram852_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram852_run0 0 0 4 5 (59891209889708) true).map Grid.toRows)
private def box36647_15_gram852_right : Option (Grid 11) := box36647_15_gram852_rightRows.map Grid.ofRows
private theorem box36647_15_gram852_right_eq : splitChild? row36647Orientation.signs box36647_15_gram852_run0 0 0 4 5 (59891209889708) true = box36647_15_gram852_right := by decide +kernel

private def box36647_15_gram853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram852_left.bind (run row36647Orientation.signs 8 0x605250618041725481546052a9614051502185a686a4765491542154a45242a67495a4659564825461544251))).map Grid.toRows)
private def box36647_15_gram853_run0 : Option (Grid 11) := box36647_15_gram853_run0Rows.map Grid.ofRows
private theorem box36647_15_gram853_run0_eq : (box36647_15_gram852_left.bind (run row36647Orientation.signs 8 0x605250618041725481546052a9614051502185a686a4765491542154a45242a67495a4659564825461544251)) = box36647_15_gram853_run0 := by decide +kernel

private def box36647_15_gram853_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram853_run0.bind (run row36647Orientation.signs 8 0x605250618041725481546052a9614051502185a686a4765491542154))).map Grid.toRows)
private def box36647_15_gram853_run8 : Option (Grid 11) := box36647_15_gram853_run8Rows.map Grid.ofRows
private theorem box36647_15_gram853_run8_eq : (box36647_15_gram853_run0.bind (run row36647Orientation.signs 8 0x605250618041725481546052a9614051502185a686a4765491542154)) = box36647_15_gram853_run8 := by decide +kernel

private def box36647_15_gram853_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram853_run8.bind (run row36647Orientation.signs 6 0x605250618041725481546052))).map Grid.toRows)
private def box36647_15_gram853_run16 : Option (Grid 11) := box36647_15_gram853_run16Rows.map Grid.ofRows
private theorem box36647_15_gram853_run16_eq : (box36647_15_gram853_run8.bind (run row36647Orientation.signs 6 0x605250618041725481546052)) = box36647_15_gram853_run16 := by decide +kernel

private theorem box36647_15_gram853_run : box36647_15_gram852_left.bind (run row36647Orientation.signs 22 0x605250618041725481546052a9614051502185a686a4765491542154a45242a67495a4659564825461544251) = box36647_15_gram853_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x605250618041725481546052a9614051502185a686a4765491542154a45242a67495a4659564825461544251 box36647_15_gram853_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x605250618041725481546052a9614051502185a686a4765491542154 box36647_15_gram853_run8_eq (box36647_15_gram853_run16_eq))

private def box36647_15_gram853_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram853_run16 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram853_left : Option (Grid 11) := box36647_15_gram853_leftRows.map Grid.ofRows
private theorem box36647_15_gram853_left_eq : splitChild? row36647Orientation.signs box36647_15_gram853_run16 0 0 4 6 (-194956254764688) false = box36647_15_gram853_left := by decide +kernel

private def box36647_15_gram853_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram853_run16 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram853_right : Option (Grid 11) := box36647_15_gram853_rightRows.map Grid.ofRows
private theorem box36647_15_gram853_right_eq : splitChild? row36647Orientation.signs box36647_15_gram853_run16 0 0 4 6 (-194956254764688) true = box36647_15_gram853_right := by decide +kernel

private def box36647_15_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram853_left.bind (run row36647Orientation.signs 8 0x4085407550848054708380738072407287427061745140515021712085a682a642a672a5a76586a476548254715421547083a452a742874282a642a67495a4657465869495646154))).map Grid.toRows)
private def box36647_15_gram854_run0 : Option (Grid 11) := box36647_15_gram854_run0Rows.map Grid.ofRows
private theorem box36647_15_gram854_run0_eq : (box36647_15_gram853_left.bind (run row36647Orientation.signs 8 0x4085407550848054708380738072407287427061745140515021712085a682a642a672a5a76586a476548254715421547083a452a742874282a642a67495a4657465869495646154)) = box36647_15_gram854_run0 := by decide +kernel

private def box36647_15_gram854_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram854_run0.bind (run row36647Orientation.signs 8 0x4085407550848054708380738072407287427061745140515021712085a682a642a672a5a76586a476548254715421547083a452a7428742))).map Grid.toRows)
private def box36647_15_gram854_run8 : Option (Grid 11) := box36647_15_gram854_run8Rows.map Grid.ofRows
private theorem box36647_15_gram854_run8_eq : (box36647_15_gram854_run0.bind (run row36647Orientation.signs 8 0x4085407550848054708380738072407287427061745140515021712085a682a642a672a5a76586a476548254715421547083a452a7428742)) = box36647_15_gram854_run8 := by decide +kernel

private def box36647_15_gram854_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram854_run8.bind (run row36647Orientation.signs 8 0x4085407550848054708380738072407287427061745140515021712085a682a642a672a5a76586a4))).map Grid.toRows)
private def box36647_15_gram854_run16 : Option (Grid 11) := box36647_15_gram854_run16Rows.map Grid.ofRows
private theorem box36647_15_gram854_run16_eq : (box36647_15_gram854_run8.bind (run row36647Orientation.signs 8 0x4085407550848054708380738072407287427061745140515021712085a682a642a672a5a76586a4)) = box36647_15_gram854_run16 := by decide +kernel

private def box36647_15_gram854_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram854_run16.bind (run row36647Orientation.signs 8 0x408540755084805470838073807240728742706174514051))).map Grid.toRows)
private def box36647_15_gram854_run24 : Option (Grid 11) := box36647_15_gram854_run24Rows.map Grid.ofRows
private theorem box36647_15_gram854_run24_eq : (box36647_15_gram854_run16.bind (run row36647Orientation.signs 8 0x408540755084805470838073807240728742706174514051)) = box36647_15_gram854_run24 := by decide +kernel

private def box36647_15_gram854_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram854_run24.bind (run row36647Orientation.signs 4 0x4085407550848054))).map Grid.toRows)
private def box36647_15_gram854_run32 : Option (Grid 11) := box36647_15_gram854_run32Rows.map Grid.ofRows
private theorem box36647_15_gram854_run32_eq : (box36647_15_gram854_run24.bind (run row36647Orientation.signs 4 0x4085407550848054)) = box36647_15_gram854_run32 := by decide +kernel

private theorem box36647_15_gram854_run : box36647_15_gram853_left.bind (run row36647Orientation.signs 36 0x4085407550848054708380738072407287427061745140515021712085a682a642a672a5a76586a476548254715421547083a452a742874282a642a67495a4657465869495646154) = box36647_15_gram854_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x4085407550848054708380738072407287427061745140515021712085a682a642a672a5a76586a476548254715421547083a452a742874282a642a67495a4657465869495646154 box36647_15_gram854_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x4085407550848054708380738072407287427061745140515021712085a682a642a672a5a76586a476548254715421547083a452a7428742 box36647_15_gram854_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x4085407550848054708380738072407287427061745140515021712085a682a642a672a5a76586a4 box36647_15_gram854_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x408540755084805470838073807240728742706174514051 box36647_15_gram854_run24_eq (box36647_15_gram854_run32_eq))))

def box36647_15_gram854 : Tree 11 := .close 36 0x4085407550848054708380738072407287427061745140515021712085a682a642a672a5a76586a476548254715421547083a452a742874282a642a67495a4657465869495646154
private theorem box36647_15_gram854_checked : box36647_15_gram854.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram853_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram854_run (by decide +kernel)

private def box36647_15_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram853_right.bind (run row36647Orientation.signs 8 0x207170212170712072107254715421547083807387427061804181a942a674957195a465a1659864956486546154))).map Grid.toRows)
private def box36647_15_gram855_run0 : Option (Grid 11) := box36647_15_gram855_run0Rows.map Grid.ofRows
private theorem box36647_15_gram855_run0_eq : (box36647_15_gram853_right.bind (run row36647Orientation.signs 8 0x207170212170712072107254715421547083807387427061804181a942a674957195a465a1659864956486546154)) = box36647_15_gram855_run0 := by decide +kernel

private def box36647_15_gram855_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram855_run0.bind (run row36647Orientation.signs 8 0x207170212170712072107254715421547083807387427061804181a942a6))).map Grid.toRows)
private def box36647_15_gram855_run8 : Option (Grid 11) := box36647_15_gram855_run8Rows.map Grid.ofRows
private theorem box36647_15_gram855_run8_eq : (box36647_15_gram855_run0.bind (run row36647Orientation.signs 8 0x207170212170712072107254715421547083807387427061804181a942a6)) = box36647_15_gram855_run8 := by decide +kernel

private def box36647_15_gram855_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram855_run8.bind (run row36647Orientation.signs 7 0x2071702121707120721072547154))).map Grid.toRows)
private def box36647_15_gram855_run16 : Option (Grid 11) := box36647_15_gram855_run16Rows.map Grid.ofRows
private theorem box36647_15_gram855_run16_eq : (box36647_15_gram855_run8.bind (run row36647Orientation.signs 7 0x2071702121707120721072547154)) = box36647_15_gram855_run16 := by decide +kernel

private theorem box36647_15_gram855_run : box36647_15_gram853_right.bind (run row36647Orientation.signs 23 0x207170212170712072107254715421547083807387427061804181a942a674957195a465a1659864956486546154) = box36647_15_gram855_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x207170212170712072107254715421547083807387427061804181a942a674957195a465a1659864956486546154 box36647_15_gram855_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x207170212170712072107254715421547083807387427061804181a942a6 box36647_15_gram855_run8_eq (box36647_15_gram855_run16_eq))

def box36647_15_gram855 : Tree 11 := .close 23 0x207170212170712072107254715421547083807387427061804181a942a674957195a465a1659864956486546154
private theorem box36647_15_gram855_checked : box36647_15_gram855.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram853_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram855_run (by decide +kernel)

def box36647_15_gram853 : Tree 11 := .split 22 0x605250618041725481546052a9614051502185a686a4765491542154a45242a67495a4659564825461544251 4 6 (-194956254764688) box36647_15_gram854 box36647_15_gram855
private theorem box36647_15_gram853_checked : box36647_15_gram853.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram852_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram853_run box36647_15_gram853_left_eq box36647_15_gram853_right_eq box36647_15_gram854_checked box36647_15_gram855_checked

private def box36647_15_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram852_right.bind (run row36647Orientation.signs 8 0x60525061405172a56052a7917691a961502186a47654915481547154215442a67495a4657465a1659564825461544251))).map Grid.toRows)
private def box36647_15_gram856_run0 : Option (Grid 11) := box36647_15_gram856_run0Rows.map Grid.ofRows
private theorem box36647_15_gram856_run0_eq : (box36647_15_gram852_right.bind (run row36647Orientation.signs 8 0x60525061405172a56052a7917691a961502186a47654915481547154215442a67495a4657465a1659564825461544251)) = box36647_15_gram856_run0 := by decide +kernel

private def box36647_15_gram856_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram856_run0.bind (run row36647Orientation.signs 8 0x60525061405172a56052a7917691a961502186a47654915481547154215442a6))).map Grid.toRows)
private def box36647_15_gram856_run8 : Option (Grid 11) := box36647_15_gram856_run8Rows.map Grid.ofRows
private theorem box36647_15_gram856_run8_eq : (box36647_15_gram856_run0.bind (run row36647Orientation.signs 8 0x60525061405172a56052a7917691a961502186a47654915481547154215442a6)) = box36647_15_gram856_run8 := by decide +kernel

private def box36647_15_gram856_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram856_run8.bind (run row36647Orientation.signs 8 0x60525061405172a56052a7917691a961))).map Grid.toRows)
private def box36647_15_gram856_run16 : Option (Grid 11) := box36647_15_gram856_run16Rows.map Grid.ofRows
private theorem box36647_15_gram856_run16_eq : (box36647_15_gram856_run8.bind (run row36647Orientation.signs 8 0x60525061405172a56052a7917691a961)) = box36647_15_gram856_run16 := by decide +kernel

private theorem box36647_15_gram856_run : box36647_15_gram852_right.bind (run row36647Orientation.signs 24 0x60525061405172a56052a7917691a961502186a47654915481547154215442a67495a4657465a1659564825461544251) = box36647_15_gram856_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x60525061405172a56052a7917691a961502186a47654915481547154215442a67495a4657465a1659564825461544251 box36647_15_gram856_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x60525061405172a56052a7917691a961502186a47654915481547154215442a6 box36647_15_gram856_run8_eq (box36647_15_gram856_run16_eq))

private def box36647_15_gram856_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram856_run16 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram856_left : Option (Grid 11) := box36647_15_gram856_leftRows.map Grid.ofRows
private theorem box36647_15_gram856_left_eq : splitChild? row36647Orientation.signs box36647_15_gram856_run16 0 0 4 6 (-194956254764688) false = box36647_15_gram856_left := by decide +kernel

private def box36647_15_gram856_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram856_run16 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram856_right : Option (Grid 11) := box36647_15_gram856_rightRows.map Grid.ofRows
private theorem box36647_15_gram856_right_eq : splitChild? row36647Orientation.signs box36647_15_gram856_run16 0 0 4 6 (-194956254764688) true = box36647_15_gram856_right := by decide +kernel

private def box36647_15_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram856_left.bind (run row36647Orientation.signs 8 0x40a990a840a8a0989085a0655084985480548073907260724072a45287427691a961706140515021712085a942a6927672a5a7959854765482549154715421547083a452a7428742a961804185a981a985a642a67495a4657465a1659864956486546154))).map Grid.toRows)
private def box36647_15_gram857_run0 : Option (Grid 11) := box36647_15_gram857_run0Rows.map Grid.ofRows
private theorem box36647_15_gram857_run0_eq : (box36647_15_gram856_left.bind (run row36647Orientation.signs 8 0x40a990a840a8a0989085a0655084985480548073907260724072a45287427691a961706140515021712085a942a6927672a5a7959854765482549154715421547083a452a7428742a961804185a981a985a642a67495a4657465a1659864956486546154)) = box36647_15_gram857_run0 := by decide +kernel

private def box36647_15_gram857_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram857_run0.bind (run row36647Orientation.signs 8 0x40a990a840a8a0989085a0655084985480548073907260724072a45287427691a961706140515021712085a942a6927672a5a7959854765482549154715421547083a452a7428742a961804185a981a985a642a6))).map Grid.toRows)
private def box36647_15_gram857_run8 : Option (Grid 11) := box36647_15_gram857_run8Rows.map Grid.ofRows
private theorem box36647_15_gram857_run8_eq : (box36647_15_gram857_run0.bind (run row36647Orientation.signs 8 0x40a990a840a8a0989085a0655084985480548073907260724072a45287427691a961706140515021712085a942a6927672a5a7959854765482549154715421547083a452a7428742a961804185a981a985a642a6)) = box36647_15_gram857_run8 := by decide +kernel

private def box36647_15_gram857_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram857_run8.bind (run row36647Orientation.signs 8 0x40a990a840a8a0989085a0655084985480548073907260724072a45287427691a961706140515021712085a942a6927672a5a7959854765482549154715421547083a452))).map Grid.toRows)
private def box36647_15_gram857_run16 : Option (Grid 11) := box36647_15_gram857_run16Rows.map Grid.ofRows
private theorem box36647_15_gram857_run16_eq : (box36647_15_gram857_run8.bind (run row36647Orientation.signs 8 0x40a990a840a8a0989085a0655084985480548073907260724072a45287427691a961706140515021712085a942a6927672a5a7959854765482549154715421547083a452)) = box36647_15_gram857_run16 := by decide +kernel

private def box36647_15_gram857_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram857_run16.bind (run row36647Orientation.signs 8 0x40a990a840a8a0989085a0655084985480548073907260724072a45287427691a961706140515021712085a942a6927672a5a795))).map Grid.toRows)
private def box36647_15_gram857_run24 : Option (Grid 11) := box36647_15_gram857_run24Rows.map Grid.ofRows
private theorem box36647_15_gram857_run24_eq : (box36647_15_gram857_run16.bind (run row36647Orientation.signs 8 0x40a990a840a8a0989085a0655084985480548073907260724072a45287427691a961706140515021712085a942a6927672a5a795)) = box36647_15_gram857_run24 := by decide +kernel

private def box36647_15_gram857_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram857_run24.bind (run row36647Orientation.signs 8 0x40a990a840a8a0989085a0655084985480548073907260724072a45287427691a9617061))).map Grid.toRows)
private def box36647_15_gram857_run32 : Option (Grid 11) := box36647_15_gram857_run32Rows.map Grid.ofRows
private theorem box36647_15_gram857_run32_eq : (box36647_15_gram857_run24.bind (run row36647Orientation.signs 8 0x40a990a840a8a0989085a0655084985480548073907260724072a45287427691a9617061)) = box36647_15_gram857_run32 := by decide +kernel

private def box36647_15_gram857_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram857_run32.bind (run row36647Orientation.signs 8 0x40a990a840a8a0989085a0655084985480548073))).map Grid.toRows)
private def box36647_15_gram857_run40 : Option (Grid 11) := box36647_15_gram857_run40Rows.map Grid.ofRows
private theorem box36647_15_gram857_run40_eq : (box36647_15_gram857_run32.bind (run row36647Orientation.signs 8 0x40a990a840a8a0989085a0655084985480548073)) = box36647_15_gram857_run40 := by decide +kernel

private def box36647_15_gram857_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram857_run40.bind (run row36647Orientation.signs 2 0x40a990a8))).map Grid.toRows)
private def box36647_15_gram857_run48 : Option (Grid 11) := box36647_15_gram857_run48Rows.map Grid.ofRows
private theorem box36647_15_gram857_run48_eq : (box36647_15_gram857_run40.bind (run row36647Orientation.signs 2 0x40a990a8)) = box36647_15_gram857_run48 := by decide +kernel

private theorem box36647_15_gram857_run : box36647_15_gram856_left.bind (run row36647Orientation.signs 50 0x40a990a840a8a0989085a0655084985480548073907260724072a45287427691a961706140515021712085a942a6927672a5a7959854765482549154715421547083a452a7428742a961804185a981a985a642a67495a4657465a1659864956486546154) = box36647_15_gram857_run48 :=
  run_from_eq row36647Orientation.signs 8 42 0x40a990a840a8a0989085a0655084985480548073907260724072a45287427691a961706140515021712085a942a6927672a5a7959854765482549154715421547083a452a7428742a961804185a981a985a642a67495a4657465a1659864956486546154 box36647_15_gram857_run0_eq (run_from_eq row36647Orientation.signs 8 34 0x40a990a840a8a0989085a0655084985480548073907260724072a45287427691a961706140515021712085a942a6927672a5a7959854765482549154715421547083a452a7428742a961804185a981a985a642a6 box36647_15_gram857_run8_eq (run_from_eq row36647Orientation.signs 8 26 0x40a990a840a8a0989085a0655084985480548073907260724072a45287427691a961706140515021712085a942a6927672a5a7959854765482549154715421547083a452 box36647_15_gram857_run16_eq (run_from_eq row36647Orientation.signs 8 18 0x40a990a840a8a0989085a0655084985480548073907260724072a45287427691a961706140515021712085a942a6927672a5a795 box36647_15_gram857_run24_eq (run_from_eq row36647Orientation.signs 8 10 0x40a990a840a8a0989085a0655084985480548073907260724072a45287427691a9617061 box36647_15_gram857_run32_eq (run_from_eq row36647Orientation.signs 8 2 0x40a990a840a8a0989085a0655084985480548073 box36647_15_gram857_run40_eq (box36647_15_gram857_run48_eq))))))

def box36647_15_gram857 : Tree 11 := .close 50 0x40a990a840a8a0989085a0655084985480548073907260724072a45287427691a961706140515021712085a942a6927672a5a7959854765482549154715421547083a452a7428742a961804185a981a985a642a67495a4657465a1659864956486546154
private theorem box36647_15_gram857_checked : box36647_15_gram857.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram856_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram857_run (by decide +kernel)

private def box36647_15_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram856_right.bind (run row36647Orientation.signs 8 0x814040a880738742706140518041a021502181a942a674957195a465a1652165986495646154))).map Grid.toRows)
private def box36647_15_gram858_run0 : Option (Grid 11) := box36647_15_gram858_run0Rows.map Grid.ofRows
private theorem box36647_15_gram858_run0_eq : (box36647_15_gram856_right.bind (run row36647Orientation.signs 8 0x814040a880738742706140518041a021502181a942a674957195a465a1652165986495646154)) = box36647_15_gram858_run0 := by decide +kernel

private def box36647_15_gram858_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram858_run0.bind (run row36647Orientation.signs 8 0x814040a880738742706140518041a021502181a942a6))).map Grid.toRows)
private def box36647_15_gram858_run8 : Option (Grid 11) := box36647_15_gram858_run8Rows.map Grid.ofRows
private theorem box36647_15_gram858_run8_eq : (box36647_15_gram858_run0.bind (run row36647Orientation.signs 8 0x814040a880738742706140518041a021502181a942a6)) = box36647_15_gram858_run8 := by decide +kernel

private def box36647_15_gram858_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram858_run8.bind (run row36647Orientation.signs 3 0x814040a88073))).map Grid.toRows)
private def box36647_15_gram858_run16 : Option (Grid 11) := box36647_15_gram858_run16Rows.map Grid.ofRows
private theorem box36647_15_gram858_run16_eq : (box36647_15_gram858_run8.bind (run row36647Orientation.signs 3 0x814040a88073)) = box36647_15_gram858_run16 := by decide +kernel

private theorem box36647_15_gram858_run : box36647_15_gram856_right.bind (run row36647Orientation.signs 19 0x814040a880738742706140518041a021502181a942a674957195a465a1652165986495646154) = box36647_15_gram858_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x814040a880738742706140518041a021502181a942a674957195a465a1652165986495646154 box36647_15_gram858_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x814040a880738742706140518041a021502181a942a6 box36647_15_gram858_run8_eq (box36647_15_gram858_run16_eq))

def box36647_15_gram858 : Tree 11 := .close 19 0x814040a880738742706140518041a021502181a942a674957195a465a1652165986495646154
private theorem box36647_15_gram858_checked : box36647_15_gram858.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram856_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram858_run (by decide +kernel)

def box36647_15_gram856 : Tree 11 := .split 24 0x60525061405172a56052a7917691a961502186a47654915481547154215442a67495a4657465a1659564825461544251 4 6 (-194956254764688) box36647_15_gram857 box36647_15_gram858
private theorem box36647_15_gram856_checked : box36647_15_gram856.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram852_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram856_run box36647_15_gram856_left_eq box36647_15_gram856_right_eq box36647_15_gram857_checked box36647_15_gram858_checked

def box36647_15_gram852 : Tree 11 := .split 8 0x81a6a265a165716561546152a0525061 4 5 (59891209889708) box36647_15_gram853 box36647_15_gram856
private theorem box36647_15_gram852_checked : box36647_15_gram852.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram851_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram852_run box36647_15_gram852_left_eq box36647_15_gram852_right_eq box36647_15_gram853_checked box36647_15_gram856_checked

private def box36647_15_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram851_right.bind (run row36647Orientation.signs 7 0x85a6a265716595646152a0525061))).map Grid.toRows)
private def box36647_15_gram859_run0 : Option (Grid 11) := box36647_15_gram859_run0Rows.map Grid.ofRows
private theorem box36647_15_gram859_run0_eq : (box36647_15_gram851_right.bind (run row36647Orientation.signs 7 0x85a6a265716595646152a0525061)) = box36647_15_gram859_run0 := by decide +kernel

private theorem box36647_15_gram859_run : box36647_15_gram851_right.bind (run row36647Orientation.signs 7 0x85a6a265716595646152a0525061) = box36647_15_gram859_run0 :=
  box36647_15_gram859_run0_eq

private def box36647_15_gram859_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram859_run0 0 0 4 5 (59891209889708) false).map Grid.toRows)
private def box36647_15_gram859_left : Option (Grid 11) := box36647_15_gram859_leftRows.map Grid.ofRows
private theorem box36647_15_gram859_left_eq : splitChild? row36647Orientation.signs box36647_15_gram859_run0 0 0 4 5 (59891209889708) false = box36647_15_gram859_left := by decide +kernel

private def box36647_15_gram859_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram859_run0 0 0 4 5 (59891209889708) true).map Grid.toRows)
private def box36647_15_gram859_right : Option (Grid 11) := box36647_15_gram859_rightRows.map Grid.ofRows
private theorem box36647_15_gram859_right_eq : splitChild? row36647Orientation.signs box36647_15_gram859_run0 0 0 4 5 (59891209889708) true = box36647_15_gram859_right := by decide +kernel

private def box36647_15_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram859_left.bind (run row36647Orientation.signs 8 0x8041312085a998548154605285a99854a9614051502185a981a991542154a96142a6a465a1659564915461544251))).map Grid.toRows)
private def box36647_15_gram860_run0 : Option (Grid 11) := box36647_15_gram860_run0Rows.map Grid.ofRows
private theorem box36647_15_gram860_run0_eq : (box36647_15_gram859_left.bind (run row36647Orientation.signs 8 0x8041312085a998548154605285a99854a9614051502185a981a991542154a96142a6a465a1659564915461544251)) = box36647_15_gram860_run0 := by decide +kernel

private def box36647_15_gram860_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram860_run0.bind (run row36647Orientation.signs 8 0x8041312085a998548154605285a99854a9614051502185a981a991542154))).map Grid.toRows)
private def box36647_15_gram860_run8 : Option (Grid 11) := box36647_15_gram860_run8Rows.map Grid.ofRows
private theorem box36647_15_gram860_run8_eq : (box36647_15_gram860_run0.bind (run row36647Orientation.signs 8 0x8041312085a998548154605285a99854a9614051502185a981a991542154)) = box36647_15_gram860_run8 := by decide +kernel

private def box36647_15_gram860_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram860_run8.bind (run row36647Orientation.signs 7 0x8041312085a998548154605285a9))).map Grid.toRows)
private def box36647_15_gram860_run16 : Option (Grid 11) := box36647_15_gram860_run16Rows.map Grid.ofRows
private theorem box36647_15_gram860_run16_eq : (box36647_15_gram860_run8.bind (run row36647Orientation.signs 7 0x8041312085a998548154605285a9)) = box36647_15_gram860_run16 := by decide +kernel

private theorem box36647_15_gram860_run : box36647_15_gram859_left.bind (run row36647Orientation.signs 23 0x8041312085a998548154605285a99854a9614051502185a981a991542154a96142a6a465a1659564915461544251) = box36647_15_gram860_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x8041312085a998548154605285a99854a9614051502185a981a991542154a96142a6a465a1659564915461544251 box36647_15_gram860_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x8041312085a998548154605285a99854a9614051502185a981a991542154 box36647_15_gram860_run8_eq (box36647_15_gram860_run16_eq))

private def box36647_15_gram860_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram860_run16 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram860_left : Option (Grid 11) := box36647_15_gram860_leftRows.map Grid.ofRows
private theorem box36647_15_gram860_left_eq : splitChild? row36647Orientation.signs box36647_15_gram860_run16 0 0 4 6 (-194956254764688) false = box36647_15_gram860_left := by decide +kernel

private def box36647_15_gram860_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram860_run16 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram860_right : Option (Grid 11) := box36647_15_gram860_rightRows.map Grid.ofRows
private theorem box36647_15_gram860_right_eq : splitChild? row36647Orientation.signs box36647_15_gram860_run16 0 0 4 6 (-194956254764688) true = box36647_15_gram860_right := by decide +kernel

private def box36647_15_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram860_left.bind (run row36647Orientation.signs 8 0x4073745340537043504374827082437280724072874253428732408170618230321082a943a85397319792763274985481547154315470839372807260728742a34253427691745132707120821085a982a993a843a8927672a5a7959854875481547083a342a7917691a961706180415021327085a943a89854875476549254915481547154215470836052a961a361506185a942a687957495a4657465a165956463546154))).map Grid.toRows)
private def box36647_15_gram861_run0 : Option (Grid 11) := box36647_15_gram861_run0Rows.map Grid.ofRows
private theorem box36647_15_gram861_run0_eq : (box36647_15_gram860_left.bind (run row36647Orientation.signs 8 0x4073745340537043504374827082437280724072874253428732408170618230321082a943a85397319792763274985481547154315470839372807260728742a34253427691745132707120821085a982a993a843a8927672a5a7959854875481547083a342a7917691a961706180415021327085a943a89854875476549254915481547154215470836052a961a361506185a942a687957495a4657465a165956463546154)) = box36647_15_gram861_run0 := by decide +kernel

private def box36647_15_gram861_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram861_run0.bind (run row36647Orientation.signs 8 0x4073745340537043504374827082437280724072874253428732408170618230321082a943a85397319792763274985481547154315470839372807260728742a34253427691745132707120821085a982a993a843a8927672a5a7959854875481547083a342a7917691a961706180415021327085a943a89854875476549254915481547154215470836052a961a361506185a942a6))).map Grid.toRows)
private def box36647_15_gram861_run8 : Option (Grid 11) := box36647_15_gram861_run8Rows.map Grid.ofRows
private theorem box36647_15_gram861_run8_eq : (box36647_15_gram861_run0.bind (run row36647Orientation.signs 8 0x4073745340537043504374827082437280724072874253428732408170618230321082a943a85397319792763274985481547154315470839372807260728742a34253427691745132707120821085a982a993a843a8927672a5a7959854875481547083a342a7917691a961706180415021327085a943a89854875476549254915481547154215470836052a961a361506185a942a6)) = box36647_15_gram861_run8 := by decide +kernel

private def box36647_15_gram861_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram861_run8.bind (run row36647Orientation.signs 8 0x4073745340537043504374827082437280724072874253428732408170618230321082a943a85397319792763274985481547154315470839372807260728742a34253427691745132707120821085a982a993a843a8927672a5a7959854875481547083a342a7917691a961706180415021327085a943a89854875476549254915481547154))).map Grid.toRows)
private def box36647_15_gram861_run16 : Option (Grid 11) := box36647_15_gram861_run16Rows.map Grid.ofRows
private theorem box36647_15_gram861_run16_eq : (box36647_15_gram861_run8.bind (run row36647Orientation.signs 8 0x4073745340537043504374827082437280724072874253428732408170618230321082a943a85397319792763274985481547154315470839372807260728742a34253427691745132707120821085a982a993a843a8927672a5a7959854875481547083a342a7917691a961706180415021327085a943a89854875476549254915481547154)) = box36647_15_gram861_run16 := by decide +kernel

private def box36647_15_gram861_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram861_run16.bind (run row36647Orientation.signs 8 0x4073745340537043504374827082437280724072874253428732408170618230321082a943a85397319792763274985481547154315470839372807260728742a34253427691745132707120821085a982a993a843a8927672a5a7959854875481547083a342a7917691a961706180415021327085a9))).map Grid.toRows)
private def box36647_15_gram861_run24 : Option (Grid 11) := box36647_15_gram861_run24Rows.map Grid.ofRows
private theorem box36647_15_gram861_run24_eq : (box36647_15_gram861_run16.bind (run row36647Orientation.signs 8 0x4073745340537043504374827082437280724072874253428732408170618230321082a943a85397319792763274985481547154315470839372807260728742a34253427691745132707120821085a982a993a843a8927672a5a7959854875481547083a342a7917691a961706180415021327085a9)) = box36647_15_gram861_run24 := by decide +kernel

private def box36647_15_gram861_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram861_run24.bind (run row36647Orientation.signs 8 0x4073745340537043504374827082437280724072874253428732408170618230321082a943a85397319792763274985481547154315470839372807260728742a34253427691745132707120821085a982a993a843a8927672a5a7959854875481547083a342))).map Grid.toRows)
private def box36647_15_gram861_run32 : Option (Grid 11) := box36647_15_gram861_run32Rows.map Grid.ofRows
private theorem box36647_15_gram861_run32_eq : (box36647_15_gram861_run24.bind (run row36647Orientation.signs 8 0x4073745340537043504374827082437280724072874253428732408170618230321082a943a85397319792763274985481547154315470839372807260728742a34253427691745132707120821085a982a993a843a8927672a5a7959854875481547083a342)) = box36647_15_gram861_run32 := by decide +kernel

private def box36647_15_gram861_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram861_run32.bind (run row36647Orientation.signs 8 0x4073745340537043504374827082437280724072874253428732408170618230321082a943a85397319792763274985481547154315470839372807260728742a34253427691745132707120821085a982a993a843a8))).map Grid.toRows)
private def box36647_15_gram861_run40 : Option (Grid 11) := box36647_15_gram861_run40Rows.map Grid.ofRows
private theorem box36647_15_gram861_run40_eq : (box36647_15_gram861_run32.bind (run row36647Orientation.signs 8 0x4073745340537043504374827082437280724072874253428732408170618230321082a943a85397319792763274985481547154315470839372807260728742a34253427691745132707120821085a982a993a843a8)) = box36647_15_gram861_run40 := by decide +kernel

private def box36647_15_gram861_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram861_run40.bind (run row36647Orientation.signs 8 0x4073745340537043504374827082437280724072874253428732408170618230321082a943a85397319792763274985481547154315470839372807260728742a34253427691))).map Grid.toRows)
private def box36647_15_gram861_run48 : Option (Grid 11) := box36647_15_gram861_run48Rows.map Grid.ofRows
private theorem box36647_15_gram861_run48_eq : (box36647_15_gram861_run40.bind (run row36647Orientation.signs 8 0x4073745340537043504374827082437280724072874253428732408170618230321082a943a85397319792763274985481547154315470839372807260728742a34253427691)) = box36647_15_gram861_run48 := by decide +kernel

private def box36647_15_gram861_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram861_run48.bind (run row36647Orientation.signs 8 0x4073745340537043504374827082437280724072874253428732408170618230321082a943a853973197927632749854815471543154))).map Grid.toRows)
private def box36647_15_gram861_run56 : Option (Grid 11) := box36647_15_gram861_run56Rows.map Grid.ofRows
private theorem box36647_15_gram861_run56_eq : (box36647_15_gram861_run48.bind (run row36647Orientation.signs 8 0x4073745340537043504374827082437280724072874253428732408170618230321082a943a853973197927632749854815471543154)) = box36647_15_gram861_run56 := by decide +kernel

private def box36647_15_gram861_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram861_run56.bind (run row36647Orientation.signs 8 0x4073745340537043504374827082437280724072874253428732408170618230321082a943a8))).map Grid.toRows)
private def box36647_15_gram861_run64 : Option (Grid 11) := box36647_15_gram861_run64Rows.map Grid.ofRows
private theorem box36647_15_gram861_run64_eq : (box36647_15_gram861_run56.bind (run row36647Orientation.signs 8 0x4073745340537043504374827082437280724072874253428732408170618230321082a943a8)) = box36647_15_gram861_run64 := by decide +kernel

private def box36647_15_gram861_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram861_run64.bind (run row36647Orientation.signs 8 0x40737453405370435043748270824372807240728742))).map Grid.toRows)
private def box36647_15_gram861_run72 : Option (Grid 11) := box36647_15_gram861_run72Rows.map Grid.ofRows
private theorem box36647_15_gram861_run72_eq : (box36647_15_gram861_run64.bind (run row36647Orientation.signs 8 0x40737453405370435043748270824372807240728742)) = box36647_15_gram861_run72 := by decide +kernel

private def box36647_15_gram861_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram861_run72.bind (run row36647Orientation.signs 3 0x407374534053))).map Grid.toRows)
private def box36647_15_gram861_run80 : Option (Grid 11) := box36647_15_gram861_run80Rows.map Grid.ofRows
private theorem box36647_15_gram861_run80_eq : (box36647_15_gram861_run72.bind (run row36647Orientation.signs 3 0x407374534053)) = box36647_15_gram861_run80 := by decide +kernel

private theorem box36647_15_gram861_run : box36647_15_gram860_left.bind (run row36647Orientation.signs 83 0x4073745340537043504374827082437280724072874253428732408170618230321082a943a85397319792763274985481547154315470839372807260728742a34253427691745132707120821085a982a993a843a8927672a5a7959854875481547083a342a7917691a961706180415021327085a943a89854875476549254915481547154215470836052a961a361506185a942a687957495a4657465a165956463546154) = box36647_15_gram861_run80 :=
  run_from_eq row36647Orientation.signs 8 75 0x4073745340537043504374827082437280724072874253428732408170618230321082a943a85397319792763274985481547154315470839372807260728742a34253427691745132707120821085a982a993a843a8927672a5a7959854875481547083a342a7917691a961706180415021327085a943a89854875476549254915481547154215470836052a961a361506185a942a687957495a4657465a165956463546154 box36647_15_gram861_run0_eq (run_from_eq row36647Orientation.signs 8 67 0x4073745340537043504374827082437280724072874253428732408170618230321082a943a85397319792763274985481547154315470839372807260728742a34253427691745132707120821085a982a993a843a8927672a5a7959854875481547083a342a7917691a961706180415021327085a943a89854875476549254915481547154215470836052a961a361506185a942a6 box36647_15_gram861_run8_eq (run_from_eq row36647Orientation.signs 8 59 0x4073745340537043504374827082437280724072874253428732408170618230321082a943a85397319792763274985481547154315470839372807260728742a34253427691745132707120821085a982a993a843a8927672a5a7959854875481547083a342a7917691a961706180415021327085a943a89854875476549254915481547154 box36647_15_gram861_run16_eq (run_from_eq row36647Orientation.signs 8 51 0x4073745340537043504374827082437280724072874253428732408170618230321082a943a85397319792763274985481547154315470839372807260728742a34253427691745132707120821085a982a993a843a8927672a5a7959854875481547083a342a7917691a961706180415021327085a9 box36647_15_gram861_run24_eq (run_from_eq row36647Orientation.signs 8 43 0x4073745340537043504374827082437280724072874253428732408170618230321082a943a85397319792763274985481547154315470839372807260728742a34253427691745132707120821085a982a993a843a8927672a5a7959854875481547083a342 box36647_15_gram861_run32_eq (run_from_eq row36647Orientation.signs 8 35 0x4073745340537043504374827082437280724072874253428732408170618230321082a943a85397319792763274985481547154315470839372807260728742a34253427691745132707120821085a982a993a843a8 box36647_15_gram861_run40_eq (run_from_eq row36647Orientation.signs 8 27 0x4073745340537043504374827082437280724072874253428732408170618230321082a943a85397319792763274985481547154315470839372807260728742a34253427691 box36647_15_gram861_run48_eq (run_from_eq row36647Orientation.signs 8 19 0x4073745340537043504374827082437280724072874253428732408170618230321082a943a853973197927632749854815471543154 box36647_15_gram861_run56_eq (run_from_eq row36647Orientation.signs 8 11 0x4073745340537043504374827082437280724072874253428732408170618230321082a943a8 box36647_15_gram861_run64_eq (run_from_eq row36647Orientation.signs 8 3 0x40737453405370435043748270824372807240728742 box36647_15_gram861_run72_eq (box36647_15_gram861_run80_eq))))))))))

def box36647_15_gram861 : Tree 11 := .close 83 0x4073745340537043504374827082437280724072874253428732408170618230321082a943a85397319792763274985481547154315470839372807260728742a34253427691745132707120821085a982a993a843a8927672a5a7959854875481547083a342a7917691a961706180415021327085a943a89854875476549254915481547154215470836052a961a361506185a942a687957495a4657465a165956463546154
private theorem box36647_15_gram861_checked : box36647_15_gram861.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram860_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram861_run (by decide +kernel)

private def box36647_15_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram860_right.bind (run row36647Orientation.signs 8 0x4085407570838073408170618041502187547654815471542154605250614051502185a942a67495a465216595646154))).map Grid.toRows)
private def box36647_15_gram862_run0 : Option (Grid 11) := box36647_15_gram862_run0Rows.map Grid.ofRows
private theorem box36647_15_gram862_run0_eq : (box36647_15_gram860_right.bind (run row36647Orientation.signs 8 0x4085407570838073408170618041502187547654815471542154605250614051502185a942a67495a465216595646154)) = box36647_15_gram862_run0 := by decide +kernel

private def box36647_15_gram862_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram862_run0.bind (run row36647Orientation.signs 8 0x4085407570838073408170618041502187547654815471542154605250614051))).map Grid.toRows)
private def box36647_15_gram862_run8 : Option (Grid 11) := box36647_15_gram862_run8Rows.map Grid.ofRows
private theorem box36647_15_gram862_run8_eq : (box36647_15_gram862_run0.bind (run row36647Orientation.signs 8 0x4085407570838073408170618041502187547654815471542154605250614051)) = box36647_15_gram862_run8 := by decide +kernel

private def box36647_15_gram862_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram862_run8.bind (run row36647Orientation.signs 8 0x40854075708380734081706180415021))).map Grid.toRows)
private def box36647_15_gram862_run16 : Option (Grid 11) := box36647_15_gram862_run16Rows.map Grid.ofRows
private theorem box36647_15_gram862_run16_eq : (box36647_15_gram862_run8.bind (run row36647Orientation.signs 8 0x40854075708380734081706180415021)) = box36647_15_gram862_run16 := by decide +kernel

private theorem box36647_15_gram862_run : box36647_15_gram860_right.bind (run row36647Orientation.signs 24 0x4085407570838073408170618041502187547654815471542154605250614051502185a942a67495a465216595646154) = box36647_15_gram862_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x4085407570838073408170618041502187547654815471542154605250614051502185a942a67495a465216595646154 box36647_15_gram862_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x4085407570838073408170618041502187547654815471542154605250614051 box36647_15_gram862_run8_eq (box36647_15_gram862_run16_eq))

def box36647_15_gram862 : Tree 11 := .close 24 0x4085407570838073408170618041502187547654815471542154605250614051502185a942a67495a465216595646154
private theorem box36647_15_gram862_checked : box36647_15_gram862.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram860_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram862_run (by decide +kernel)

def box36647_15_gram860 : Tree 11 := .split 23 0x8041312085a998548154605285a99854a9614051502185a981a991542154a96142a6a465a1659564915461544251 4 6 (-194956254764688) box36647_15_gram861 box36647_15_gram862
private theorem box36647_15_gram860_checked : box36647_15_gram860.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram859_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram860_run box36647_15_gram860_left_eq box36647_15_gram860_right_eq box36647_15_gram861_checked box36647_15_gram862_checked

private def box36647_15_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram859_right.bind (run row36647Orientation.signs 8 0x9854a361312085a998546052a9615021327085a981a9915470626052a96150617465a165216595646354915461544251))).map Grid.toRows)
private def box36647_15_gram863_run0 : Option (Grid 11) := box36647_15_gram863_run0Rows.map Grid.ofRows
private theorem box36647_15_gram863_run0_eq : (box36647_15_gram859_right.bind (run row36647Orientation.signs 8 0x9854a361312085a998546052a9615021327085a981a9915470626052a96150617465a165216595646354915461544251)) = box36647_15_gram863_run0 := by decide +kernel

private def box36647_15_gram863_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram863_run0.bind (run row36647Orientation.signs 8 0x9854a361312085a998546052a9615021327085a981a9915470626052a9615061))).map Grid.toRows)
private def box36647_15_gram863_run8 : Option (Grid 11) := box36647_15_gram863_run8Rows.map Grid.ofRows
private theorem box36647_15_gram863_run8_eq : (box36647_15_gram863_run0.bind (run row36647Orientation.signs 8 0x9854a361312085a998546052a9615021327085a981a9915470626052a9615061)) = box36647_15_gram863_run8 := by decide +kernel

private def box36647_15_gram863_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram863_run8.bind (run row36647Orientation.signs 8 0x9854a361312085a998546052a9615021))).map Grid.toRows)
private def box36647_15_gram863_run16 : Option (Grid 11) := box36647_15_gram863_run16Rows.map Grid.ofRows
private theorem box36647_15_gram863_run16_eq : (box36647_15_gram863_run8.bind (run row36647Orientation.signs 8 0x9854a361312085a998546052a9615021)) = box36647_15_gram863_run16 := by decide +kernel

private theorem box36647_15_gram863_run : box36647_15_gram859_right.bind (run row36647Orientation.signs 24 0x9854a361312085a998546052a9615021327085a981a9915470626052a96150617465a165216595646354915461544251) = box36647_15_gram863_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x9854a361312085a998546052a9615021327085a981a9915470626052a96150617465a165216595646354915461544251 box36647_15_gram863_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x9854a361312085a998546052a9615021327085a981a9915470626052a9615061 box36647_15_gram863_run8_eq (box36647_15_gram863_run16_eq))

private def box36647_15_gram863_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram863_run16 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram863_left : Option (Grid 11) := box36647_15_gram863_leftRows.map Grid.ofRows
private theorem box36647_15_gram863_left_eq : splitChild? row36647Orientation.signs box36647_15_gram863_run16 0 0 4 6 (-194956254764688) false = box36647_15_gram863_left := by decide +kernel

private def box36647_15_gram863_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram863_run16 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram863_right : Option (Grid 11) := box36647_15_gram863_rightRows.map Grid.ofRows
private theorem box36647_15_gram863_right_eq : splitChild? row36647Orientation.signs box36647_15_gram863_run16 0 0 4 6 (-194956254764688) true = box36647_15_gram863_right := by decide +kernel

private def box36647_15_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram863_left.bind (run row36647Orientation.signs 8 0x759495747453435153413120321043a85397329731848154a342316085a993a863a843a8927672a598548654a342a7917691a961327085a943a8985491547154215470626052a342a9615061765185a943a842a67495a4657465a16595646154))).map Grid.toRows)
private def box36647_15_gram864_run0 : Option (Grid 11) := box36647_15_gram864_run0Rows.map Grid.ofRows
private theorem box36647_15_gram864_run0_eq : (box36647_15_gram863_left.bind (run row36647Orientation.signs 8 0x759495747453435153413120321043a85397329731848154a342316085a993a863a843a8927672a598548654a342a7917691a961327085a943a8985491547154215470626052a342a9615061765185a943a842a67495a4657465a16595646154)) = box36647_15_gram864_run0 := by decide +kernel

private def box36647_15_gram864_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram864_run0.bind (run row36647Orientation.signs 8 0x759495747453435153413120321043a85397329731848154a342316085a993a863a843a8927672a598548654a342a7917691a961327085a943a8985491547154215470626052a342a9615061765185a9))).map Grid.toRows)
private def box36647_15_gram864_run8 : Option (Grid 11) := box36647_15_gram864_run8Rows.map Grid.ofRows
private theorem box36647_15_gram864_run8_eq : (box36647_15_gram864_run0.bind (run row36647Orientation.signs 8 0x759495747453435153413120321043a85397329731848154a342316085a993a863a843a8927672a598548654a342a7917691a961327085a943a8985491547154215470626052a342a9615061765185a9)) = box36647_15_gram864_run8 := by decide +kernel

private def box36647_15_gram864_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram864_run8.bind (run row36647Orientation.signs 8 0x759495747453435153413120321043a85397329731848154a342316085a993a863a843a8927672a598548654a342a7917691a961327085a943a8985491547154))).map Grid.toRows)
private def box36647_15_gram864_run16 : Option (Grid 11) := box36647_15_gram864_run16Rows.map Grid.ofRows
private theorem box36647_15_gram864_run16_eq : (box36647_15_gram864_run8.bind (run row36647Orientation.signs 8 0x759495747453435153413120321043a85397329731848154a342316085a993a863a843a8927672a598548654a342a7917691a961327085a943a8985491547154)) = box36647_15_gram864_run16 := by decide +kernel

private def box36647_15_gram864_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram864_run16.bind (run row36647Orientation.signs 8 0x759495747453435153413120321043a85397329731848154a342316085a993a863a843a8927672a598548654a342a791))).map Grid.toRows)
private def box36647_15_gram864_run24 : Option (Grid 11) := box36647_15_gram864_run24Rows.map Grid.ofRows
private theorem box36647_15_gram864_run24_eq : (box36647_15_gram864_run16.bind (run row36647Orientation.signs 8 0x759495747453435153413120321043a85397329731848154a342316085a993a863a843a8927672a598548654a342a791)) = box36647_15_gram864_run24 := by decide +kernel

private def box36647_15_gram864_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram864_run24.bind (run row36647Orientation.signs 8 0x759495747453435153413120321043a85397329731848154a342316085a993a8))).map Grid.toRows)
private def box36647_15_gram864_run32 : Option (Grid 11) := box36647_15_gram864_run32Rows.map Grid.ofRows
private theorem box36647_15_gram864_run32_eq : (box36647_15_gram864_run24.bind (run row36647Orientation.signs 8 0x759495747453435153413120321043a85397329731848154a342316085a993a8)) = box36647_15_gram864_run32 := by decide +kernel

private def box36647_15_gram864_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram864_run32.bind (run row36647Orientation.signs 8 0x759495747453435153413120321043a8))).map Grid.toRows)
private def box36647_15_gram864_run40 : Option (Grid 11) := box36647_15_gram864_run40Rows.map Grid.ofRows
private theorem box36647_15_gram864_run40_eq : (box36647_15_gram864_run32.bind (run row36647Orientation.signs 8 0x759495747453435153413120321043a8)) = box36647_15_gram864_run40 := by decide +kernel

private theorem box36647_15_gram864_run : box36647_15_gram863_left.bind (run row36647Orientation.signs 48 0x759495747453435153413120321043a85397329731848154a342316085a993a863a843a8927672a598548654a342a7917691a961327085a943a8985491547154215470626052a342a9615061765185a943a842a67495a4657465a16595646154) = box36647_15_gram864_run40 :=
  run_from_eq row36647Orientation.signs 8 40 0x759495747453435153413120321043a85397329731848154a342316085a993a863a843a8927672a598548654a342a7917691a961327085a943a8985491547154215470626052a342a9615061765185a943a842a67495a4657465a16595646154 box36647_15_gram864_run0_eq (run_from_eq row36647Orientation.signs 8 32 0x759495747453435153413120321043a85397329731848154a342316085a993a863a843a8927672a598548654a342a7917691a961327085a943a8985491547154215470626052a342a9615061765185a9 box36647_15_gram864_run8_eq (run_from_eq row36647Orientation.signs 8 24 0x759495747453435153413120321043a85397329731848154a342316085a993a863a843a8927672a598548654a342a7917691a961327085a943a8985491547154 box36647_15_gram864_run16_eq (run_from_eq row36647Orientation.signs 8 16 0x759495747453435153413120321043a85397329731848154a342316085a993a863a843a8927672a598548654a342a791 box36647_15_gram864_run24_eq (run_from_eq row36647Orientation.signs 8 8 0x759495747453435153413120321043a85397329731848154a342316085a993a8 box36647_15_gram864_run32_eq (box36647_15_gram864_run40_eq)))))

def box36647_15_gram864 : Tree 11 := .close 48 0x759495747453435153413120321043a85397329731848154a342316085a993a863a843a8927672a598548654a342a7917691a961327085a943a8985491547154215470626052a342a9615061765185a943a842a67495a4657465a16595646154
private theorem box36647_15_gram864_checked : box36647_15_gram864.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram863_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram864_run (by decide +kernel)

private def box36647_15_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram863_right.bind (run row36647Orientation.signs 8 0x40a88054807370614051a021502185a987547654715421546052a961a061506185a942a67495a465a16595646154))).map Grid.toRows)
private def box36647_15_gram865_run0 : Option (Grid 11) := box36647_15_gram865_run0Rows.map Grid.ofRows
private theorem box36647_15_gram865_run0_eq : (box36647_15_gram863_right.bind (run row36647Orientation.signs 8 0x40a88054807370614051a021502185a987547654715421546052a961a061506185a942a67495a465a16595646154)) = box36647_15_gram865_run0 := by decide +kernel

private def box36647_15_gram865_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram865_run0.bind (run row36647Orientation.signs 8 0x40a88054807370614051a021502185a987547654715421546052a961a061))).map Grid.toRows)
private def box36647_15_gram865_run8 : Option (Grid 11) := box36647_15_gram865_run8Rows.map Grid.ofRows
private theorem box36647_15_gram865_run8_eq : (box36647_15_gram865_run0.bind (run row36647Orientation.signs 8 0x40a88054807370614051a021502185a987547654715421546052a961a061)) = box36647_15_gram865_run8 := by decide +kernel

private def box36647_15_gram865_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram865_run8.bind (run row36647Orientation.signs 7 0x40a88054807370614051a0215021))).map Grid.toRows)
private def box36647_15_gram865_run16 : Option (Grid 11) := box36647_15_gram865_run16Rows.map Grid.ofRows
private theorem box36647_15_gram865_run16_eq : (box36647_15_gram865_run8.bind (run row36647Orientation.signs 7 0x40a88054807370614051a0215021)) = box36647_15_gram865_run16 := by decide +kernel

private theorem box36647_15_gram865_run : box36647_15_gram863_right.bind (run row36647Orientation.signs 23 0x40a88054807370614051a021502185a987547654715421546052a961a061506185a942a67495a465a16595646154) = box36647_15_gram865_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x40a88054807370614051a021502185a987547654715421546052a961a061506185a942a67495a465a16595646154 box36647_15_gram865_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x40a88054807370614051a021502185a987547654715421546052a961a061 box36647_15_gram865_run8_eq (box36647_15_gram865_run16_eq))

def box36647_15_gram865 : Tree 11 := .close 23 0x40a88054807370614051a021502185a987547654715421546052a961a061506185a942a67495a465a16595646154
private theorem box36647_15_gram865_checked : box36647_15_gram865.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram863_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram865_run (by decide +kernel)

def box36647_15_gram863 : Tree 11 := .split 24 0x9854a361312085a998546052a9615021327085a981a9915470626052a96150617465a165216595646354915461544251 4 6 (-194956254764688) box36647_15_gram864 box36647_15_gram865
private theorem box36647_15_gram863_checked : box36647_15_gram863.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram859_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram863_run box36647_15_gram863_left_eq box36647_15_gram863_right_eq box36647_15_gram864_checked box36647_15_gram865_checked

def box36647_15_gram859 : Tree 11 := .split 7 0x85a6a265716595646152a0525061 4 5 (59891209889708) box36647_15_gram860 box36647_15_gram863
private theorem box36647_15_gram859_checked : box36647_15_gram859.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram851_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram859_run box36647_15_gram859_left_eq box36647_15_gram859_right_eq box36647_15_gram860_checked box36647_15_gram863_checked

def box36647_15_gram851 : Tree 11 := .split 11 0x21546152425142a621a6619498649154a49686949564 5 6 (115145091884018) box36647_15_gram852 box36647_15_gram859
private theorem box36647_15_gram851_checked : box36647_15_gram851.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram850_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram851_run box36647_15_gram851_left_eq box36647_15_gram851_right_eq box36647_15_gram852_checked box36647_15_gram859_checked

private def box36647_15_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram850_right.bind (run row36647Orientation.signs 8 0x8254a452a0525061425142a6216561949154a4526152425142a621a6a465619498649564))).map Grid.toRows)
private def box36647_15_gram866_run0 : Option (Grid 11) := box36647_15_gram866_run0Rows.map Grid.ofRows
private theorem box36647_15_gram866_run0_eq : (box36647_15_gram850_right.bind (run row36647Orientation.signs 8 0x8254a452a0525061425142a6216561949154a4526152425142a621a6a465619498649564)) = box36647_15_gram866_run0 := by decide +kernel

private def box36647_15_gram866_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram866_run0.bind (run row36647Orientation.signs 8 0x8254a452a0525061425142a6216561949154a452))).map Grid.toRows)
private def box36647_15_gram866_run8 : Option (Grid 11) := box36647_15_gram866_run8Rows.map Grid.ofRows
private theorem box36647_15_gram866_run8_eq : (box36647_15_gram866_run0.bind (run row36647Orientation.signs 8 0x8254a452a0525061425142a6216561949154a452)) = box36647_15_gram866_run8 := by decide +kernel

private def box36647_15_gram866_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram866_run8.bind (run row36647Orientation.signs 2 0x8254a452))).map Grid.toRows)
private def box36647_15_gram866_run16 : Option (Grid 11) := box36647_15_gram866_run16Rows.map Grid.ofRows
private theorem box36647_15_gram866_run16_eq : (box36647_15_gram866_run8.bind (run row36647Orientation.signs 2 0x8254a452)) = box36647_15_gram866_run16 := by decide +kernel

private theorem box36647_15_gram866_run : box36647_15_gram850_right.bind (run row36647Orientation.signs 18 0x8254a452a0525061425142a6216561949154a4526152425142a621a6a465619498649564) = box36647_15_gram866_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x8254a452a0525061425142a6216561949154a4526152425142a621a6a465619498649564 box36647_15_gram866_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x8254a452a0525061425142a6216561949154a452 box36647_15_gram866_run8_eq (box36647_15_gram866_run16_eq))

private def box36647_15_gram866_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram866_run16 0 0 5 6 (115145091884018) false).map Grid.toRows)
private def box36647_15_gram866_left : Option (Grid 11) := box36647_15_gram866_leftRows.map Grid.ofRows
private theorem box36647_15_gram866_left_eq : splitChild? row36647Orientation.signs box36647_15_gram866_run16 0 0 5 6 (115145091884018) false = box36647_15_gram866_left := by decide +kernel

private def box36647_15_gram866_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram866_run16 0 0 5 6 (115145091884018) true).map Grid.toRows)
private def box36647_15_gram866_right : Option (Grid 11) := box36647_15_gram866_rightRows.map Grid.ofRows
private theorem box36647_15_gram866_right_eq : splitChild? row36647Orientation.signs box36647_15_gram866_run16 0 0 5 6 (115145091884018) true = box36647_15_gram866_right := by decide +kernel

private def box36647_15_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram866_left.bind (run row36647Orientation.signs 8 0x805385434351534180415021435031205397937532749354725421545342743243a8539742a6a452a3429342327043a842a69254725470837492a4528742a342405180415021327081a943a842a682a498647254215470837492a452874240518041502181a992a642a686a482a472542154a452a9614051502142a67495a465a265a1652165956461546152))).map Grid.toRows)
private def box36647_15_gram867_run0 : Option (Grid 11) := box36647_15_gram867_run0Rows.map Grid.ofRows
private theorem box36647_15_gram867_run0_eq : (box36647_15_gram866_left.bind (run row36647Orientation.signs 8 0x805385434351534180415021435031205397937532749354725421545342743243a8539742a6a452a3429342327043a842a69254725470837492a4528742a342405180415021327081a943a842a682a498647254215470837492a452874240518041502181a992a642a686a482a472542154a452a9614051502142a67495a465a265a1652165956461546152)) = box36647_15_gram867_run0 := by decide +kernel

private def box36647_15_gram867_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram867_run0.bind (run row36647Orientation.signs 8 0x805385434351534180415021435031205397937532749354725421545342743243a8539742a6a452a3429342327043a842a69254725470837492a4528742a342405180415021327081a943a842a682a498647254215470837492a452874240518041502181a992a642a686a482a472542154a452a9614051502142a6))).map Grid.toRows)
private def box36647_15_gram867_run8 : Option (Grid 11) := box36647_15_gram867_run8Rows.map Grid.ofRows
private theorem box36647_15_gram867_run8_eq : (box36647_15_gram867_run0.bind (run row36647Orientation.signs 8 0x805385434351534180415021435031205397937532749354725421545342743243a8539742a6a452a3429342327043a842a69254725470837492a4528742a342405180415021327081a943a842a682a498647254215470837492a452874240518041502181a992a642a686a482a472542154a452a9614051502142a6)) = box36647_15_gram867_run8 := by decide +kernel

private def box36647_15_gram867_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram867_run8.bind (run row36647Orientation.signs 8 0x805385434351534180415021435031205397937532749354725421545342743243a8539742a6a452a3429342327043a842a69254725470837492a4528742a342405180415021327081a943a842a682a498647254215470837492a452874240518041502181a992a642a686a4))).map Grid.toRows)
private def box36647_15_gram867_run16 : Option (Grid 11) := box36647_15_gram867_run16Rows.map Grid.ofRows
private theorem box36647_15_gram867_run16_eq : (box36647_15_gram867_run8.bind (run row36647Orientation.signs 8 0x805385434351534180415021435031205397937532749354725421545342743243a8539742a6a452a3429342327043a842a69254725470837492a4528742a342405180415021327081a943a842a682a498647254215470837492a452874240518041502181a992a642a686a4)) = box36647_15_gram867_run16 := by decide +kernel

private def box36647_15_gram867_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram867_run16.bind (run row36647Orientation.signs 8 0x805385434351534180415021435031205397937532749354725421545342743243a8539742a6a452a3429342327043a842a69254725470837492a4528742a342405180415021327081a943a842a682a498647254215470837492a452))).map Grid.toRows)
private def box36647_15_gram867_run24 : Option (Grid 11) := box36647_15_gram867_run24Rows.map Grid.ofRows
private theorem box36647_15_gram867_run24_eq : (box36647_15_gram867_run16.bind (run row36647Orientation.signs 8 0x805385434351534180415021435031205397937532749354725421545342743243a8539742a6a452a3429342327043a842a69254725470837492a4528742a342405180415021327081a943a842a682a498647254215470837492a452)) = box36647_15_gram867_run24 := by decide +kernel

private def box36647_15_gram867_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram867_run24.bind (run row36647Orientation.signs 8 0x805385434351534180415021435031205397937532749354725421545342743243a8539742a6a452a3429342327043a842a69254725470837492a4528742a342405180415021327081a943a8))).map Grid.toRows)
private def box36647_15_gram867_run32 : Option (Grid 11) := box36647_15_gram867_run32Rows.map Grid.ofRows
private theorem box36647_15_gram867_run32_eq : (box36647_15_gram867_run24.bind (run row36647Orientation.signs 8 0x805385434351534180415021435031205397937532749354725421545342743243a8539742a6a452a3429342327043a842a69254725470837492a4528742a342405180415021327081a943a8)) = box36647_15_gram867_run32 := by decide +kernel

private def box36647_15_gram867_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram867_run32.bind (run row36647Orientation.signs 8 0x805385434351534180415021435031205397937532749354725421545342743243a8539742a6a452a3429342327043a842a69254725470837492a452))).map Grid.toRows)
private def box36647_15_gram867_run40 : Option (Grid 11) := box36647_15_gram867_run40Rows.map Grid.ofRows
private theorem box36647_15_gram867_run40_eq : (box36647_15_gram867_run32.bind (run row36647Orientation.signs 8 0x805385434351534180415021435031205397937532749354725421545342743243a8539742a6a452a3429342327043a842a69254725470837492a452)) = box36647_15_gram867_run40 := by decide +kernel

private def box36647_15_gram867_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram867_run40.bind (run row36647Orientation.signs 8 0x805385434351534180415021435031205397937532749354725421545342743243a8539742a6a452a3429342))).map Grid.toRows)
private def box36647_15_gram867_run48 : Option (Grid 11) := box36647_15_gram867_run48Rows.map Grid.ofRows
private theorem box36647_15_gram867_run48_eq : (box36647_15_gram867_run40.bind (run row36647Orientation.signs 8 0x805385434351534180415021435031205397937532749354725421545342743243a8539742a6a452a3429342)) = box36647_15_gram867_run48 := by decide +kernel

private def box36647_15_gram867_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram867_run48.bind (run row36647Orientation.signs 8 0x80538543435153418041502143503120539793753274935472542154))).map Grid.toRows)
private def box36647_15_gram867_run56 : Option (Grid 11) := box36647_15_gram867_run56Rows.map Grid.ofRows
private theorem box36647_15_gram867_run56_eq : (box36647_15_gram867_run48.bind (run row36647Orientation.signs 8 0x80538543435153418041502143503120539793753274935472542154)) = box36647_15_gram867_run56 := by decide +kernel

private def box36647_15_gram867_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram867_run56.bind (run row36647Orientation.signs 6 0x805385434351534180415021))).map Grid.toRows)
private def box36647_15_gram867_run64 : Option (Grid 11) := box36647_15_gram867_run64Rows.map Grid.ofRows
private theorem box36647_15_gram867_run64_eq : (box36647_15_gram867_run56.bind (run row36647Orientation.signs 6 0x805385434351534180415021)) = box36647_15_gram867_run64 := by decide +kernel

private theorem box36647_15_gram867_run : box36647_15_gram866_left.bind (run row36647Orientation.signs 70 0x805385434351534180415021435031205397937532749354725421545342743243a8539742a6a452a3429342327043a842a69254725470837492a4528742a342405180415021327081a943a842a682a498647254215470837492a452874240518041502181a992a642a686a482a472542154a452a9614051502142a67495a465a265a1652165956461546152) = box36647_15_gram867_run64 :=
  run_from_eq row36647Orientation.signs 8 62 0x805385434351534180415021435031205397937532749354725421545342743243a8539742a6a452a3429342327043a842a69254725470837492a4528742a342405180415021327081a943a842a682a498647254215470837492a452874240518041502181a992a642a686a482a472542154a452a9614051502142a67495a465a265a1652165956461546152 box36647_15_gram867_run0_eq (run_from_eq row36647Orientation.signs 8 54 0x805385434351534180415021435031205397937532749354725421545342743243a8539742a6a452a3429342327043a842a69254725470837492a4528742a342405180415021327081a943a842a682a498647254215470837492a452874240518041502181a992a642a686a482a472542154a452a9614051502142a6 box36647_15_gram867_run8_eq (run_from_eq row36647Orientation.signs 8 46 0x805385434351534180415021435031205397937532749354725421545342743243a8539742a6a452a3429342327043a842a69254725470837492a4528742a342405180415021327081a943a842a682a498647254215470837492a452874240518041502181a992a642a686a4 box36647_15_gram867_run16_eq (run_from_eq row36647Orientation.signs 8 38 0x805385434351534180415021435031205397937532749354725421545342743243a8539742a6a452a3429342327043a842a69254725470837492a4528742a342405180415021327081a943a842a682a498647254215470837492a452 box36647_15_gram867_run24_eq (run_from_eq row36647Orientation.signs 8 30 0x805385434351534180415021435031205397937532749354725421545342743243a8539742a6a452a3429342327043a842a69254725470837492a4528742a342405180415021327081a943a8 box36647_15_gram867_run32_eq (run_from_eq row36647Orientation.signs 8 22 0x805385434351534180415021435031205397937532749354725421545342743243a8539742a6a452a3429342327043a842a69254725470837492a452 box36647_15_gram867_run40_eq (run_from_eq row36647Orientation.signs 8 14 0x805385434351534180415021435031205397937532749354725421545342743243a8539742a6a452a3429342 box36647_15_gram867_run48_eq (run_from_eq row36647Orientation.signs 8 6 0x80538543435153418041502143503120539793753274935472542154 box36647_15_gram867_run56_eq (box36647_15_gram867_run64_eq))))))))

def box36647_15_gram867 : Tree 11 := .close 70 0x805385434351534180415021435031205397937532749354725421545342743243a8539742a6a452a3429342327043a842a69254725470837492a4528742a342405180415021327081a943a842a682a498647254215470837492a452874240518041502181a992a642a686a482a472542154a452a9614051502142a67495a465a265a1652165956461546152
private theorem box36647_15_gram867_checked : box36647_15_gram867.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram866_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram867_run (by decide +kernel)

private def box36647_15_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram866_right.bind (run row36647Orientation.signs 8 0x85a9a96185a642a69154a45242a6a465a265a165956461546152))).map Grid.toRows)
private def box36647_15_gram868_run0 : Option (Grid 11) := box36647_15_gram868_run0Rows.map Grid.ofRows
private theorem box36647_15_gram868_run0_eq : (box36647_15_gram866_right.bind (run row36647Orientation.signs 8 0x85a9a96185a642a69154a45242a6a465a265a165956461546152)) = box36647_15_gram868_run0 := by decide +kernel

private def box36647_15_gram868_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram868_run0.bind (run row36647Orientation.signs 5 0x85a9a96185a642a69154))).map Grid.toRows)
private def box36647_15_gram868_run8 : Option (Grid 11) := box36647_15_gram868_run8Rows.map Grid.ofRows
private theorem box36647_15_gram868_run8_eq : (box36647_15_gram868_run0.bind (run row36647Orientation.signs 5 0x85a9a96185a642a69154)) = box36647_15_gram868_run8 := by decide +kernel

private theorem box36647_15_gram868_run : box36647_15_gram866_right.bind (run row36647Orientation.signs 13 0x85a9a96185a642a69154a45242a6a465a265a165956461546152) = box36647_15_gram868_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x85a9a96185a642a69154a45242a6a465a265a165956461546152 box36647_15_gram868_run0_eq (box36647_15_gram868_run8_eq)

private def box36647_15_gram868_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram868_run8 0 0 4 5 (59891209889708) false).map Grid.toRows)
private def box36647_15_gram868_left : Option (Grid 11) := box36647_15_gram868_leftRows.map Grid.ofRows
private theorem box36647_15_gram868_left_eq : splitChild? row36647Orientation.signs box36647_15_gram868_run8 0 0 4 5 (59891209889708) false = box36647_15_gram868_left := by decide +kernel

private def box36647_15_gram868_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram868_run8 0 0 4 5 (59891209889708) true).map Grid.toRows)
private def box36647_15_gram868_right : Option (Grid 11) := box36647_15_gram868_rightRows.map Grid.ofRows
private theorem box36647_15_gram868_right_eq : splitChild? row36647Orientation.signs box36647_15_gram868_run8 0 0 4 5 (59891209889708) true = box36647_15_gram868_right := by decide +kernel

private def box36647_15_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram868_left.bind (run row36647Orientation.signs 8 0x321031979375537432749354725471543154215453427432327043a8539742a672547083a4528742a34270617651804193a843a8915471546052a3424051502181a943a842a67495a465956498542154a4524251))).map Grid.toRows)
private def box36647_15_gram869_run0 : Option (Grid 11) := box36647_15_gram869_run0Rows.map Grid.ofRows
private theorem box36647_15_gram869_run0_eq : (box36647_15_gram868_left.bind (run row36647Orientation.signs 8 0x321031979375537432749354725471543154215453427432327043a8539742a672547083a4528742a34270617651804193a843a8915471546052a3424051502181a943a842a67495a465956498542154a4524251)) = box36647_15_gram869_run0 := by decide +kernel

private def box36647_15_gram869_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram869_run0.bind (run row36647Orientation.signs 8 0x321031979375537432749354725471543154215453427432327043a8539742a672547083a4528742a34270617651804193a843a8915471546052a3424051502181a943a8))).map Grid.toRows)
private def box36647_15_gram869_run8 : Option (Grid 11) := box36647_15_gram869_run8Rows.map Grid.ofRows
private theorem box36647_15_gram869_run8_eq : (box36647_15_gram869_run0.bind (run row36647Orientation.signs 8 0x321031979375537432749354725471543154215453427432327043a8539742a672547083a4528742a34270617651804193a843a8915471546052a3424051502181a943a8)) = box36647_15_gram869_run8 := by decide +kernel

private def box36647_15_gram869_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram869_run8.bind (run row36647Orientation.signs 8 0x321031979375537432749354725471543154215453427432327043a8539742a672547083a4528742a34270617651804193a843a8))).map Grid.toRows)
private def box36647_15_gram869_run16 : Option (Grid 11) := box36647_15_gram869_run16Rows.map Grid.ofRows
private theorem box36647_15_gram869_run16_eq : (box36647_15_gram869_run8.bind (run row36647Orientation.signs 8 0x321031979375537432749354725471543154215453427432327043a8539742a672547083a4528742a34270617651804193a843a8)) = box36647_15_gram869_run16 := by decide +kernel

private def box36647_15_gram869_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram869_run16.bind (run row36647Orientation.signs 8 0x321031979375537432749354725471543154215453427432327043a8539742a672547083))).map Grid.toRows)
private def box36647_15_gram869_run24 : Option (Grid 11) := box36647_15_gram869_run24Rows.map Grid.ofRows
private theorem box36647_15_gram869_run24_eq : (box36647_15_gram869_run16.bind (run row36647Orientation.signs 8 0x321031979375537432749354725471543154215453427432327043a8539742a672547083)) = box36647_15_gram869_run24 := by decide +kernel

private def box36647_15_gram869_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram869_run24.bind (run row36647Orientation.signs 8 0x3210319793755374327493547254715431542154))).map Grid.toRows)
private def box36647_15_gram869_run32 : Option (Grid 11) := box36647_15_gram869_run32Rows.map Grid.ofRows
private theorem box36647_15_gram869_run32_eq : (box36647_15_gram869_run24.bind (run row36647Orientation.signs 8 0x3210319793755374327493547254715431542154)) = box36647_15_gram869_run32 := by decide +kernel

private def box36647_15_gram869_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram869_run32.bind (run row36647Orientation.signs 2 0x32103197))).map Grid.toRows)
private def box36647_15_gram869_run40 : Option (Grid 11) := box36647_15_gram869_run40Rows.map Grid.ofRows
private theorem box36647_15_gram869_run40_eq : (box36647_15_gram869_run32.bind (run row36647Orientation.signs 2 0x32103197)) = box36647_15_gram869_run40 := by decide +kernel

private theorem box36647_15_gram869_run : box36647_15_gram868_left.bind (run row36647Orientation.signs 42 0x321031979375537432749354725471543154215453427432327043a8539742a672547083a4528742a34270617651804193a843a8915471546052a3424051502181a943a842a67495a465956498542154a4524251) = box36647_15_gram869_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x321031979375537432749354725471543154215453427432327043a8539742a672547083a4528742a34270617651804193a843a8915471546052a3424051502181a943a842a67495a465956498542154a4524251 box36647_15_gram869_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x321031979375537432749354725471543154215453427432327043a8539742a672547083a4528742a34270617651804193a843a8915471546052a3424051502181a943a8 box36647_15_gram869_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x321031979375537432749354725471543154215453427432327043a8539742a672547083a4528742a34270617651804193a843a8 box36647_15_gram869_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x321031979375537432749354725471543154215453427432327043a8539742a672547083 box36647_15_gram869_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x3210319793755374327493547254715431542154 box36647_15_gram869_run32_eq (box36647_15_gram869_run40_eq)))))

def box36647_15_gram869 : Tree 11 := .close 42 0x321031979375537432749354725471543154215453427432327043a8539742a672547083a4528742a34270617651804193a843a8915471546052a3424051502181a943a842a67495a465956498542154a4524251
private theorem box36647_15_gram869_checked : box36647_15_gram869.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram868_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram869_run (by decide +kernel)

private def box36647_15_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram868_right.bind (run row36647Orientation.signs 8 0x7342324043a840a872a54085a083a342a791506140518041a021502185a981a943a898549154715421546052a342a9614051502185a943a842a67495a465a165956498549154815461542154a4524251))).map Grid.toRows)
private def box36647_15_gram870_run0 : Option (Grid 11) := box36647_15_gram870_run0Rows.map Grid.ofRows
private theorem box36647_15_gram870_run0_eq : (box36647_15_gram868_right.bind (run row36647Orientation.signs 8 0x7342324043a840a872a54085a083a342a791506140518041a021502185a981a943a898549154715421546052a342a9614051502185a943a842a67495a465a165956498549154815461542154a4524251)) = box36647_15_gram870_run0 := by decide +kernel

private def box36647_15_gram870_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram870_run0.bind (run row36647Orientation.signs 8 0x7342324043a840a872a54085a083a342a791506140518041a021502185a981a943a898549154715421546052a342a9614051502185a943a842a67495a465a165))).map Grid.toRows)
private def box36647_15_gram870_run8 : Option (Grid 11) := box36647_15_gram870_run8Rows.map Grid.ofRows
private theorem box36647_15_gram870_run8_eq : (box36647_15_gram870_run0.bind (run row36647Orientation.signs 8 0x7342324043a840a872a54085a083a342a791506140518041a021502185a981a943a898549154715421546052a342a9614051502185a943a842a67495a465a165)) = box36647_15_gram870_run8 := by decide +kernel

private def box36647_15_gram870_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram870_run8.bind (run row36647Orientation.signs 8 0x7342324043a840a872a54085a083a342a791506140518041a021502185a981a943a898549154715421546052a342a961))).map Grid.toRows)
private def box36647_15_gram870_run16 : Option (Grid 11) := box36647_15_gram870_run16Rows.map Grid.ofRows
private theorem box36647_15_gram870_run16_eq : (box36647_15_gram870_run8.bind (run row36647Orientation.signs 8 0x7342324043a840a872a54085a083a342a791506140518041a021502185a981a943a898549154715421546052a342a961)) = box36647_15_gram870_run16 := by decide +kernel

private def box36647_15_gram870_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram870_run16.bind (run row36647Orientation.signs 8 0x7342324043a840a872a54085a083a342a791506140518041a021502185a981a9))).map Grid.toRows)
private def box36647_15_gram870_run24 : Option (Grid 11) := box36647_15_gram870_run24Rows.map Grid.ofRows
private theorem box36647_15_gram870_run24_eq : (box36647_15_gram870_run16.bind (run row36647Orientation.signs 8 0x7342324043a840a872a54085a083a342a791506140518041a021502185a981a9)) = box36647_15_gram870_run24 := by decide +kernel

private def box36647_15_gram870_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram870_run24.bind (run row36647Orientation.signs 8 0x7342324043a840a872a54085a083a342))).map Grid.toRows)
private def box36647_15_gram870_run32 : Option (Grid 11) := box36647_15_gram870_run32Rows.map Grid.ofRows
private theorem box36647_15_gram870_run32_eq : (box36647_15_gram870_run24.bind (run row36647Orientation.signs 8 0x7342324043a840a872a54085a083a342)) = box36647_15_gram870_run32 := by decide +kernel

private theorem box36647_15_gram870_run : box36647_15_gram868_right.bind (run row36647Orientation.signs 40 0x7342324043a840a872a54085a083a342a791506140518041a021502185a981a943a898549154715421546052a342a9614051502185a943a842a67495a465a165956498549154815461542154a4524251) = box36647_15_gram870_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x7342324043a840a872a54085a083a342a791506140518041a021502185a981a943a898549154715421546052a342a9614051502185a943a842a67495a465a165956498549154815461542154a4524251 box36647_15_gram870_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x7342324043a840a872a54085a083a342a791506140518041a021502185a981a943a898549154715421546052a342a9614051502185a943a842a67495a465a165 box36647_15_gram870_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x7342324043a840a872a54085a083a342a791506140518041a021502185a981a943a898549154715421546052a342a961 box36647_15_gram870_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x7342324043a840a872a54085a083a342a791506140518041a021502185a981a9 box36647_15_gram870_run24_eq (box36647_15_gram870_run32_eq))))

def box36647_15_gram870 : Tree 11 := .close 40 0x7342324043a840a872a54085a083a342a791506140518041a021502185a981a943a898549154715421546052a342a9614051502185a943a842a67495a465a165956498549154815461542154a4524251
private theorem box36647_15_gram870_checked : box36647_15_gram870.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram868_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram870_run (by decide +kernel)

def box36647_15_gram868 : Tree 11 := .split 13 0x85a9a96185a642a69154a45242a6a465a265a165956461546152 4 5 (59891209889708) box36647_15_gram869 box36647_15_gram870
private theorem box36647_15_gram868_checked : box36647_15_gram868.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram866_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram868_run box36647_15_gram868_left_eq box36647_15_gram868_right_eq box36647_15_gram869_checked box36647_15_gram870_checked

def box36647_15_gram866 : Tree 11 := .split 18 0x8254a452a0525061425142a6216561949154a4526152425142a621a6a465619498649564 5 6 (115145091884018) box36647_15_gram867 box36647_15_gram868
private theorem box36647_15_gram866_checked : box36647_15_gram866.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram850_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram866_run box36647_15_gram866_left_eq box36647_15_gram866_right_eq box36647_15_gram867_checked box36647_15_gram868_checked

def box36647_15_gram850 : Tree 11 := .split 2 0x91549564 4 6 (-188816934543098) box36647_15_gram851 box36647_15_gram866
theorem box36647_15_gram850_checked : box36647_15_gram850.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram849_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram850_run box36647_15_gram850_left_eq box36647_15_gram850_right_eq box36647_15_gram851_checked box36647_15_gram866_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
