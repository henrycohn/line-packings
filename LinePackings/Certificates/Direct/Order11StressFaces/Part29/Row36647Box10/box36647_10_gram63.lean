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
private def box36647_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram51_right.bind (run row36647Orientation.signs 8 0x4251216561949154615221a6619495649154))).map Grid.toRows)
private def box36647_10_gram63_run0 : Option (Grid 11) := box36647_10_gram63_run0Rows.map Grid.ofRows
private theorem box36647_10_gram63_run0_eq : (box36647_10_gram51_right.bind (run row36647Orientation.signs 8 0x4251216561949154615221a6619495649154)) = box36647_10_gram63_run0 := by decide +kernel

private def box36647_10_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram63_run0.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_10_gram63_run8 : Option (Grid 11) := box36647_10_gram63_run8Rows.map Grid.ofRows
private theorem box36647_10_gram63_run8_eq : (box36647_10_gram63_run0.bind (run row36647Orientation.signs 1 0x4251)) = box36647_10_gram63_run8 := by decide +kernel

private theorem box36647_10_gram63_run : box36647_10_gram51_right.bind (run row36647Orientation.signs 9 0x4251216561949154615221a6619495649154) = box36647_10_gram63_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x4251216561949154615221a6619495649154 box36647_10_gram63_run0_eq (box36647_10_gram63_run8_eq)

private def box36647_10_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram63_run8 0 0 4 6 (-173895602054987) false).map Grid.toRows)
private def box36647_10_gram63_left : Option (Grid 11) := box36647_10_gram63_leftRows.map Grid.ofRows
private theorem box36647_10_gram63_left_eq : splitChild? row36647Orientation.signs box36647_10_gram63_run8 0 0 4 6 (-173895602054987) false = box36647_10_gram63_left := by decide +kernel

private def box36647_10_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram63_run8 0 0 4 6 (-173895602054987) true).map Grid.toRows)
private def box36647_10_gram63_right : Option (Grid 11) := box36647_10_gram63_rightRows.map Grid.ofRows
private theorem box36647_10_gram63_right_eq : splitChild? row36647Orientation.signs box36647_10_gram63_run8 0 0 4 6 (-173895602054987) true = box36647_10_gram63_right := by decide +kernel

private def box36647_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram63_left.bind (run row36647Orientation.signs 5 0x43a8a465a49686946194))).map Grid.toRows)
private def box36647_10_gram64_run0 : Option (Grid 11) := box36647_10_gram64_run0Rows.map Grid.ofRows
private theorem box36647_10_gram64_run0_eq : (box36647_10_gram63_left.bind (run row36647Orientation.signs 5 0x43a8a465a49686946194)) = box36647_10_gram64_run0 := by decide +kernel

private theorem box36647_10_gram64_run : box36647_10_gram63_left.bind (run row36647Orientation.signs 5 0x43a8a465a49686946194) = box36647_10_gram64_run0 :=
  box36647_10_gram64_run0_eq

private def box36647_10_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram64_run0 0 0 5 6 (86218335450390) false).map Grid.toRows)
private def box36647_10_gram64_left : Option (Grid 11) := box36647_10_gram64_leftRows.map Grid.ofRows
private theorem box36647_10_gram64_left_eq : splitChild? row36647Orientation.signs box36647_10_gram64_run0 0 0 5 6 (86218335450390) false = box36647_10_gram64_left := by decide +kernel

private def box36647_10_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram64_run0 0 0 5 6 (86218335450390) true).map Grid.toRows)
private def box36647_10_gram64_right : Option (Grid 11) := box36647_10_gram64_rightRows.map Grid.ofRows
private theorem box36647_10_gram64_right_eq : splitChild? row36647Orientation.signs box36647_10_gram64_run0 0 0 5 6 (86218335450390) true = box36647_10_gram64_right := by decide +kernel

private def box36647_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram64_left.bind (run row36647Orientation.signs 8 0x32103120321086a43120a465a265216561546152))).map Grid.toRows)
private def box36647_10_gram65_run0 : Option (Grid 11) := box36647_10_gram65_run0Rows.map Grid.ofRows
private theorem box36647_10_gram65_run0_eq : (box36647_10_gram64_left.bind (run row36647Orientation.signs 8 0x32103120321086a43120a465a265216561546152)) = box36647_10_gram65_run0 := by decide +kernel

private def box36647_10_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram65_run0.bind (run row36647Orientation.signs 2 0x32103120))).map Grid.toRows)
private def box36647_10_gram65_run8 : Option (Grid 11) := box36647_10_gram65_run8Rows.map Grid.ofRows
private theorem box36647_10_gram65_run8_eq : (box36647_10_gram65_run0.bind (run row36647Orientation.signs 2 0x32103120)) = box36647_10_gram65_run8 := by decide +kernel

private theorem box36647_10_gram65_run : box36647_10_gram64_left.bind (run row36647Orientation.signs 10 0x32103120321086a43120a465a265216561546152) = box36647_10_gram65_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x32103120321086a43120a465a265216561546152 box36647_10_gram65_run0_eq (box36647_10_gram65_run8_eq)

private def box36647_10_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram65_run8 0 0 4 5 (36117040247763) false).map Grid.toRows)
private def box36647_10_gram65_left : Option (Grid 11) := box36647_10_gram65_leftRows.map Grid.ofRows
private theorem box36647_10_gram65_left_eq : splitChild? row36647Orientation.signs box36647_10_gram65_run8 0 0 4 5 (36117040247763) false = box36647_10_gram65_left := by decide +kernel

private def box36647_10_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram65_run8 0 0 4 5 (36117040247763) true).map Grid.toRows)
private def box36647_10_gram65_right : Option (Grid 11) := box36647_10_gram65_rightRows.map Grid.ofRows
private theorem box36647_10_gram65_right_eq : splitChild? row36647Orientation.signs box36647_10_gram65_run8 0 0 4 5 (36117040247763) true = box36647_10_gram65_right := by decide +kernel

private def box36647_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram65_left.bind (run row36647Orientation.signs 8 0x85a686547254749285a686547254749285a68654725474927254749292a67495a984a96495424051502185a6a46542652165956461544251))).map Grid.toRows)
private def box36647_10_gram66_run0 : Option (Grid 11) := box36647_10_gram66_run0Rows.map Grid.ofRows
private theorem box36647_10_gram66_run0_eq : (box36647_10_gram65_left.bind (run row36647Orientation.signs 8 0x85a686547254749285a686547254749285a68654725474927254749292a67495a984a96495424051502185a6a46542652165956461544251)) = box36647_10_gram66_run0 := by decide +kernel

private def box36647_10_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram66_run0.bind (run row36647Orientation.signs 8 0x85a686547254749285a686547254749285a68654725474927254749292a67495a984a96495424051))).map Grid.toRows)
private def box36647_10_gram66_run8 : Option (Grid 11) := box36647_10_gram66_run8Rows.map Grid.ofRows
private theorem box36647_10_gram66_run8_eq : (box36647_10_gram66_run0.bind (run row36647Orientation.signs 8 0x85a686547254749285a686547254749285a68654725474927254749292a67495a984a96495424051)) = box36647_10_gram66_run8 := by decide +kernel

private def box36647_10_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram66_run8.bind (run row36647Orientation.signs 8 0x85a686547254749285a686547254749285a6865472547492))).map Grid.toRows)
private def box36647_10_gram66_run16 : Option (Grid 11) := box36647_10_gram66_run16Rows.map Grid.ofRows
private theorem box36647_10_gram66_run16_eq : (box36647_10_gram66_run8.bind (run row36647Orientation.signs 8 0x85a686547254749285a686547254749285a6865472547492)) = box36647_10_gram66_run16 := by decide +kernel

private def box36647_10_gram66_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram66_run16.bind (run row36647Orientation.signs 4 0x85a6865472547492))).map Grid.toRows)
private def box36647_10_gram66_run24 : Option (Grid 11) := box36647_10_gram66_run24Rows.map Grid.ofRows
private theorem box36647_10_gram66_run24_eq : (box36647_10_gram66_run16.bind (run row36647Orientation.signs 4 0x85a6865472547492)) = box36647_10_gram66_run24 := by decide +kernel

private theorem box36647_10_gram66_run : box36647_10_gram65_left.bind (run row36647Orientation.signs 28 0x85a686547254749285a686547254749285a68654725474927254749292a67495a984a96495424051502185a6a46542652165956461544251) = box36647_10_gram66_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x85a686547254749285a686547254749285a68654725474927254749292a67495a984a96495424051502185a6a46542652165956461544251 box36647_10_gram66_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x85a686547254749285a686547254749285a68654725474927254749292a67495a984a96495424051 box36647_10_gram66_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x85a686547254749285a686547254749285a6865472547492 box36647_10_gram66_run16_eq (box36647_10_gram66_run24_eq)))

private def box36647_10_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram66_run24 0 0 4 6 (-186420925855644) false).map Grid.toRows)
private def box36647_10_gram66_left : Option (Grid 11) := box36647_10_gram66_leftRows.map Grid.ofRows
private theorem box36647_10_gram66_left_eq : splitChild? row36647Orientation.signs box36647_10_gram66_run24 0 0 4 6 (-186420925855644) false = box36647_10_gram66_left := by decide +kernel

private def box36647_10_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram66_run24 0 0 4 6 (-186420925855644) true).map Grid.toRows)
private def box36647_10_gram66_right : Option (Grid 11) := box36647_10_gram66_rightRows.map Grid.ofRows
private theorem box36647_10_gram66_right_eq : splitChild? row36647Orientation.signs box36647_10_gram66_run24 0 0 4 6 (-186420925855644) true = box36647_10_gram66_right := by decide +kernel

private def box36647_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram66_left.bind (run row36647Orientation.signs 8 0x217521949184725481547154928372838273879274929372712085a692a682a6a986a98498648564865472549154708374928742804185a692a682a642a681a6a465a1658694a9649564865461547492))).map Grid.toRows)
private def box36647_10_gram67_run0 : Option (Grid 11) := box36647_10_gram67_run0Rows.map Grid.ofRows
private theorem box36647_10_gram67_run0_eq : (box36647_10_gram66_left.bind (run row36647Orientation.signs 8 0x217521949184725481547154928372838273879274929372712085a692a682a6a986a98498648564865472549154708374928742804185a692a682a642a681a6a465a1658694a9649564865461547492)) = box36647_10_gram67_run0 := by decide +kernel

private def box36647_10_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram67_run0.bind (run row36647Orientation.signs 8 0x217521949184725481547154928372838273879274929372712085a692a682a6a986a98498648564865472549154708374928742804185a692a682a642a681a6))).map Grid.toRows)
private def box36647_10_gram67_run8 : Option (Grid 11) := box36647_10_gram67_run8Rows.map Grid.ofRows
private theorem box36647_10_gram67_run8_eq : (box36647_10_gram67_run0.bind (run row36647Orientation.signs 8 0x217521949184725481547154928372838273879274929372712085a692a682a6a986a98498648564865472549154708374928742804185a692a682a642a681a6)) = box36647_10_gram67_run8 := by decide +kernel

private def box36647_10_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram67_run8.bind (run row36647Orientation.signs 8 0x217521949184725481547154928372838273879274929372712085a692a682a6a986a984986485648654725491547083))).map Grid.toRows)
private def box36647_10_gram67_run16 : Option (Grid 11) := box36647_10_gram67_run16Rows.map Grid.ofRows
private theorem box36647_10_gram67_run16_eq : (box36647_10_gram67_run8.bind (run row36647Orientation.signs 8 0x217521949184725481547154928372838273879274929372712085a692a682a6a986a984986485648654725491547083)) = box36647_10_gram67_run16 := by decide +kernel

private def box36647_10_gram67_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram67_run16.bind (run row36647Orientation.signs 8 0x217521949184725481547154928372838273879274929372712085a692a682a6))).map Grid.toRows)
private def box36647_10_gram67_run24 : Option (Grid 11) := box36647_10_gram67_run24Rows.map Grid.ofRows
private theorem box36647_10_gram67_run24_eq : (box36647_10_gram67_run16.bind (run row36647Orientation.signs 8 0x217521949184725481547154928372838273879274929372712085a692a682a6)) = box36647_10_gram67_run24 := by decide +kernel

private def box36647_10_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram67_run24.bind (run row36647Orientation.signs 8 0x21752194918472548154715492837283))).map Grid.toRows)
private def box36647_10_gram67_run32 : Option (Grid 11) := box36647_10_gram67_run32Rows.map Grid.ofRows
private theorem box36647_10_gram67_run32_eq : (box36647_10_gram67_run24.bind (run row36647Orientation.signs 8 0x21752194918472548154715492837283)) = box36647_10_gram67_run32 := by decide +kernel

private theorem box36647_10_gram67_run : box36647_10_gram66_left.bind (run row36647Orientation.signs 40 0x217521949184725481547154928372838273879274929372712085a692a682a6a986a98498648564865472549154708374928742804185a692a682a642a681a6a465a1658694a9649564865461547492) = box36647_10_gram67_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x217521949184725481547154928372838273879274929372712085a692a682a6a986a98498648564865472549154708374928742804185a692a682a642a681a6a465a1658694a9649564865461547492 box36647_10_gram67_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x217521949184725481547154928372838273879274929372712085a692a682a6a986a98498648564865472549154708374928742804185a692a682a642a681a6 box36647_10_gram67_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x217521949184725481547154928372838273879274929372712085a692a682a6a986a984986485648654725491547083 box36647_10_gram67_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x217521949184725481547154928372838273879274929372712085a692a682a6 box36647_10_gram67_run24_eq (box36647_10_gram67_run32_eq))))

def box36647_10_gram67 : Tree 11 := .close 40 0x217521949184725481547154928372838273879274929372712085a692a682a6a986a98498648564865472549154708374928742804185a692a682a642a681a6a465a1658694a9649564865461547492
private theorem box36647_10_gram67_checked : box36647_10_gram67.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram66_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram67_run (by decide +kernel)

private def box36647_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram66_right.bind (run row36647Orientation.signs 8 0x32103197327472547154749293824382937292a682a6a984a96498648654725491548273874282a67495a46542659564))).map Grid.toRows)
private def box36647_10_gram68_run0 : Option (Grid 11) := box36647_10_gram68_run0Rows.map Grid.ofRows
private theorem box36647_10_gram68_run0_eq : (box36647_10_gram66_right.bind (run row36647Orientation.signs 8 0x32103197327472547154749293824382937292a682a6a984a96498648654725491548273874282a67495a46542659564)) = box36647_10_gram68_run0 := by decide +kernel

private def box36647_10_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram68_run0.bind (run row36647Orientation.signs 8 0x32103197327472547154749293824382937292a682a6a984a964986486547254))).map Grid.toRows)
private def box36647_10_gram68_run8 : Option (Grid 11) := box36647_10_gram68_run8Rows.map Grid.ofRows
private theorem box36647_10_gram68_run8_eq : (box36647_10_gram68_run0.bind (run row36647Orientation.signs 8 0x32103197327472547154749293824382937292a682a6a984a964986486547254)) = box36647_10_gram68_run8 := by decide +kernel

private def box36647_10_gram68_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram68_run8.bind (run row36647Orientation.signs 8 0x32103197327472547154749293824382))).map Grid.toRows)
private def box36647_10_gram68_run16 : Option (Grid 11) := box36647_10_gram68_run16Rows.map Grid.ofRows
private theorem box36647_10_gram68_run16_eq : (box36647_10_gram68_run8.bind (run row36647Orientation.signs 8 0x32103197327472547154749293824382)) = box36647_10_gram68_run16 := by decide +kernel

private theorem box36647_10_gram68_run : box36647_10_gram66_right.bind (run row36647Orientation.signs 24 0x32103197327472547154749293824382937292a682a6a984a96498648654725491548273874282a67495a46542659564) = box36647_10_gram68_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x32103197327472547154749293824382937292a682a6a984a96498648654725491548273874282a67495a46542659564 box36647_10_gram68_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x32103197327472547154749293824382937292a682a6a984a964986486547254 box36647_10_gram68_run8_eq (box36647_10_gram68_run16_eq))

def box36647_10_gram68 : Tree 11 := .close 24 0x32103197327472547154749293824382937292a682a6a984a96498648654725491548273874282a67495a46542659564
private theorem box36647_10_gram68_checked : box36647_10_gram68.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram66_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram68_run (by decide +kernel)

def box36647_10_gram66 : Tree 11 := .split 28 0x85a686547254749285a686547254749285a68654725474927254749292a67495a984a96495424051502185a6a46542652165956461544251 4 6 (-186420925855644) box36647_10_gram67 box36647_10_gram68
private theorem box36647_10_gram66_checked : box36647_10_gram66.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram65_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram66_run box36647_10_gram66_left_eq box36647_10_gram66_right_eq box36647_10_gram67_checked box36647_10_gram68_checked

private def box36647_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram65_right.bind (run row36647Orientation.signs 8 0x865485a686544051502185a64265216561544251))).map Grid.toRows)
private def box36647_10_gram69_run0 : Option (Grid 11) := box36647_10_gram69_run0Rows.map Grid.ofRows
private theorem box36647_10_gram69_run0_eq : (box36647_10_gram65_right.bind (run row36647Orientation.signs 8 0x865485a686544051502185a64265216561544251)) = box36647_10_gram69_run0 := by decide +kernel

private def box36647_10_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram69_run0.bind (run row36647Orientation.signs 2 0x865485a6))).map Grid.toRows)
private def box36647_10_gram69_run8 : Option (Grid 11) := box36647_10_gram69_run8Rows.map Grid.ofRows
private theorem box36647_10_gram69_run8_eq : (box36647_10_gram69_run0.bind (run row36647Orientation.signs 2 0x865485a6)) = box36647_10_gram69_run8 := by decide +kernel

private theorem box36647_10_gram69_run : box36647_10_gram65_right.bind (run row36647Orientation.signs 10 0x865485a686544051502185a64265216561544251) = box36647_10_gram69_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x865485a686544051502185a64265216561544251 box36647_10_gram69_run0_eq (box36647_10_gram69_run8_eq)

private def box36647_10_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram69_run8 0 0 4 6 (-186420925855644) false).map Grid.toRows)
private def box36647_10_gram69_left : Option (Grid 11) := box36647_10_gram69_leftRows.map Grid.ofRows
private theorem box36647_10_gram69_left_eq : splitChild? row36647Orientation.signs box36647_10_gram69_run8 0 0 4 6 (-186420925855644) false = box36647_10_gram69_left := by decide +kernel

private def box36647_10_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram69_run8 0 0 4 6 (-186420925855644) true).map Grid.toRows)
private def box36647_10_gram69_right : Option (Grid 11) := box36647_10_gram69_rightRows.map Grid.ofRows
private theorem box36647_10_gram69_right_eq : splitChild? row36647Orientation.signs box36647_10_gram69_run8 0 0 4 6 (-186420925855644) true = box36647_10_gram69_right := by decide +kernel

private def box36647_10_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram69_left.bind (run row36647Orientation.signs 8 0x5043438243724072504240717451405171205397509782a686547254715470837492938290728742745190418041712085a682a68194918498648654925472549154815470838742804185a682a681a67495a165869495646154))).map Grid.toRows)
private def box36647_10_gram70_run0 : Option (Grid 11) := box36647_10_gram70_run0Rows.map Grid.ofRows
private theorem box36647_10_gram70_run0_eq : (box36647_10_gram69_left.bind (run row36647Orientation.signs 8 0x5043438243724072504240717451405171205397509782a686547254715470837492938290728742745190418041712085a682a68194918498648654925472549154815470838742804185a682a681a67495a165869495646154)) = box36647_10_gram70_run0 := by decide +kernel

private def box36647_10_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram70_run0.bind (run row36647Orientation.signs 8 0x5043438243724072504240717451405171205397509782a686547254715470837492938290728742745190418041712085a682a681949184986486549254725491548154708387428041))).map Grid.toRows)
private def box36647_10_gram70_run8 : Option (Grid 11) := box36647_10_gram70_run8Rows.map Grid.ofRows
private theorem box36647_10_gram70_run8_eq : (box36647_10_gram70_run0.bind (run row36647Orientation.signs 8 0x5043438243724072504240717451405171205397509782a686547254715470837492938290728742745190418041712085a682a681949184986486549254725491548154708387428041)) = box36647_10_gram70_run8 := by decide +kernel

private def box36647_10_gram70_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram70_run8.bind (run row36647Orientation.signs 8 0x5043438243724072504240717451405171205397509782a686547254715470837492938290728742745190418041712085a682a6819491849864))).map Grid.toRows)
private def box36647_10_gram70_run16 : Option (Grid 11) := box36647_10_gram70_run16Rows.map Grid.ofRows
private theorem box36647_10_gram70_run16_eq : (box36647_10_gram70_run8.bind (run row36647Orientation.signs 8 0x5043438243724072504240717451405171205397509782a686547254715470837492938290728742745190418041712085a682a6819491849864)) = box36647_10_gram70_run16 := by decide +kernel

private def box36647_10_gram70_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram70_run16.bind (run row36647Orientation.signs 8 0x5043438243724072504240717451405171205397509782a6865472547154708374929382907287427451))).map Grid.toRows)
private def box36647_10_gram70_run24 : Option (Grid 11) := box36647_10_gram70_run24Rows.map Grid.ofRows
private theorem box36647_10_gram70_run24_eq : (box36647_10_gram70_run16.bind (run row36647Orientation.signs 8 0x5043438243724072504240717451405171205397509782a6865472547154708374929382907287427451)) = box36647_10_gram70_run24 := by decide +kernel

private def box36647_10_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram70_run24.bind (run row36647Orientation.signs 8 0x5043438243724072504240717451405171205397509782a68654))).map Grid.toRows)
private def box36647_10_gram70_run32 : Option (Grid 11) := box36647_10_gram70_run32Rows.map Grid.ofRows
private theorem box36647_10_gram70_run32_eq : (box36647_10_gram70_run24.bind (run row36647Orientation.signs 8 0x5043438243724072504240717451405171205397509782a68654)) = box36647_10_gram70_run32 := by decide +kernel

private def box36647_10_gram70_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram70_run32.bind (run row36647Orientation.signs 5 0x50434382437240725042))).map Grid.toRows)
private def box36647_10_gram70_run40 : Option (Grid 11) := box36647_10_gram70_run40Rows.map Grid.ofRows
private theorem box36647_10_gram70_run40_eq : (box36647_10_gram70_run32.bind (run row36647Orientation.signs 5 0x50434382437240725042)) = box36647_10_gram70_run40 := by decide +kernel

private theorem box36647_10_gram70_run : box36647_10_gram69_left.bind (run row36647Orientation.signs 45 0x5043438243724072504240717451405171205397509782a686547254715470837492938290728742745190418041712085a682a68194918498648654925472549154815470838742804185a682a681a67495a165869495646154) = box36647_10_gram70_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x5043438243724072504240717451405171205397509782a686547254715470837492938290728742745190418041712085a682a68194918498648654925472549154815470838742804185a682a681a67495a165869495646154 box36647_10_gram70_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x5043438243724072504240717451405171205397509782a686547254715470837492938290728742745190418041712085a682a681949184986486549254725491548154708387428041 box36647_10_gram70_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x5043438243724072504240717451405171205397509782a686547254715470837492938290728742745190418041712085a682a6819491849864 box36647_10_gram70_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x5043438243724072504240717451405171205397509782a6865472547154708374929382907287427451 box36647_10_gram70_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x5043438243724072504240717451405171205397509782a68654 box36647_10_gram70_run32_eq (box36647_10_gram70_run40_eq)))))

def box36647_10_gram70 : Tree 11 := .close 45 0x5043438243724072504240717451405171205397509782a686547254715470837492938290728742745190418041712085a682a68194918498648654925472549154815470838742804185a682a681a67495a165869495646154
private theorem box36647_10_gram70_checked : box36647_10_gram70.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram69_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram70_run (by decide +kernel)

private def box36647_10_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram69_right.bind (run row36647Orientation.signs 8 0x95747492745171209254725470838742804182a681a674954265a16595646154))).map Grid.toRows)
private def box36647_10_gram71_run0 : Option (Grid 11) := box36647_10_gram71_run0Rows.map Grid.ofRows
private theorem box36647_10_gram71_run0_eq : (box36647_10_gram69_right.bind (run row36647Orientation.signs 8 0x95747492745171209254725470838742804182a681a674954265a16595646154)) = box36647_10_gram71_run0 := by decide +kernel

private def box36647_10_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram71_run0.bind (run row36647Orientation.signs 8 0x95747492745171209254725470838742))).map Grid.toRows)
private def box36647_10_gram71_run8 : Option (Grid 11) := box36647_10_gram71_run8Rows.map Grid.ofRows
private theorem box36647_10_gram71_run8_eq : (box36647_10_gram71_run0.bind (run row36647Orientation.signs 8 0x95747492745171209254725470838742)) = box36647_10_gram71_run8 := by decide +kernel

private theorem box36647_10_gram71_run : box36647_10_gram69_right.bind (run row36647Orientation.signs 16 0x95747492745171209254725470838742804182a681a674954265a16595646154) = box36647_10_gram71_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x95747492745171209254725470838742804182a681a674954265a16595646154 box36647_10_gram71_run0_eq (box36647_10_gram71_run8_eq)

def box36647_10_gram71 : Tree 11 := .close 16 0x95747492745171209254725470838742804182a681a674954265a16595646154
private theorem box36647_10_gram71_checked : box36647_10_gram71.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram69_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram71_run (by decide +kernel)

def box36647_10_gram69 : Tree 11 := .split 10 0x865485a686544051502185a64265216561544251 4 6 (-186420925855644) box36647_10_gram70 box36647_10_gram71
private theorem box36647_10_gram69_checked : box36647_10_gram69.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram65_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram69_run box36647_10_gram69_left_eq box36647_10_gram69_right_eq box36647_10_gram70_checked box36647_10_gram71_checked

def box36647_10_gram65 : Tree 11 := .split 10 0x32103120321086a43120a465a265216561546152 4 5 (36117040247763) box36647_10_gram66 box36647_10_gram69
private theorem box36647_10_gram65_checked : box36647_10_gram65.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram64_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram65_run box36647_10_gram65_left_eq box36647_10_gram65_right_eq box36647_10_gram66_checked box36647_10_gram69_checked

private def box36647_10_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram64_right.bind (run row36647Orientation.signs 8 0x3210312086a4a465a265216561546152))).map Grid.toRows)
private def box36647_10_gram72_run0 : Option (Grid 11) := box36647_10_gram72_run0Rows.map Grid.ofRows
private theorem box36647_10_gram72_run0_eq : (box36647_10_gram64_right.bind (run row36647Orientation.signs 8 0x3210312086a4a465a265216561546152)) = box36647_10_gram72_run0 := by decide +kernel

private theorem box36647_10_gram72_run : box36647_10_gram64_right.bind (run row36647Orientation.signs 8 0x3210312086a4a465a265216561546152) = box36647_10_gram72_run0 :=
  box36647_10_gram72_run0_eq

private def box36647_10_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram72_run0 0 0 4 5 (36117040247763) false).map Grid.toRows)
private def box36647_10_gram72_left : Option (Grid 11) := box36647_10_gram72_leftRows.map Grid.ofRows
private theorem box36647_10_gram72_left_eq : splitChild? row36647Orientation.signs box36647_10_gram72_run0 0 0 4 5 (36117040247763) false = box36647_10_gram72_left := by decide +kernel

private def box36647_10_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram72_run0 0 0 4 5 (36117040247763) true).map Grid.toRows)
private def box36647_10_gram72_right : Option (Grid 11) := box36647_10_gram72_rightRows.map Grid.ofRows
private theorem box36647_10_gram72_right_eq : splitChild? row36647Orientation.signs box36647_10_gram72_run0 0 0 4 5 (36117040247763) true = box36647_10_gram72_right := by decide +kernel

private def box36647_10_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram72_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a686546052506185a686549254915460524051502185a642652165956461544251))).map Grid.toRows)
private def box36647_10_gram73_run0 : Option (Grid 11) := box36647_10_gram73_run0Rows.map Grid.ofRows
private theorem box36647_10_gram73_run0_eq : (box36647_10_gram72_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a686546052506185a686549254915460524051502185a642652165956461544251)) = box36647_10_gram73_run0 := by decide +kernel

private def box36647_10_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram73_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a686546052506185a68654925491546052))).map Grid.toRows)
private def box36647_10_gram73_run8 : Option (Grid 11) := box36647_10_gram73_run8Rows.map Grid.ofRows
private theorem box36647_10_gram73_run8_eq : (box36647_10_gram73_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a686546052506185a68654925491546052)) = box36647_10_gram73_run8 := by decide +kernel

private def box36647_10_gram73_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram73_run8.bind (run row36647Orientation.signs 5 0x85a6865485a6865485a6))).map Grid.toRows)
private def box36647_10_gram73_run16 : Option (Grid 11) := box36647_10_gram73_run16Rows.map Grid.ofRows
private theorem box36647_10_gram73_run16_eq : (box36647_10_gram73_run8.bind (run row36647Orientation.signs 5 0x85a6865485a6865485a6)) = box36647_10_gram73_run16 := by decide +kernel

private theorem box36647_10_gram73_run : box36647_10_gram72_left.bind (run row36647Orientation.signs 21 0x85a6865485a6865485a686546052506185a686549254915460524051502185a642652165956461544251) = box36647_10_gram73_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x85a6865485a6865485a686546052506185a686549254915460524051502185a642652165956461544251 box36647_10_gram73_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x85a6865485a6865485a686546052506185a68654925491546052 box36647_10_gram73_run8_eq (box36647_10_gram73_run16_eq))

private def box36647_10_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram73_run16 0 0 4 6 (-186420925855644) false).map Grid.toRows)
private def box36647_10_gram73_left : Option (Grid 11) := box36647_10_gram73_leftRows.map Grid.ofRows
private theorem box36647_10_gram73_left_eq : splitChild? row36647Orientation.signs box36647_10_gram73_run16 0 0 4 6 (-186420925855644) false = box36647_10_gram73_left := by decide +kernel

private def box36647_10_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram73_run16 0 0 4 6 (-186420925855644) true).map Grid.toRows)
private def box36647_10_gram73_right : Option (Grid 11) := box36647_10_gram73_rightRows.map Grid.ofRows
private theorem box36647_10_gram73_right_eq : splitChild? row36647Orientation.signs box36647_10_gram73_run16 0 0 4 6 (-186420925855644) true = box36647_10_gram73_right := by decide +kernel

private def box36647_10_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram73_left.bind (run row36647Orientation.signs 8 0x3210319793859184537432749864865472548154715474924382937295417120821085a692a682a642a6a48680658194a98491848564865472549154815470838742804185a682a642a681a67495a465a16586948594986495648654))).map Grid.toRows)
private def box36647_10_gram74_run0 : Option (Grid 11) := box36647_10_gram74_run0Rows.map Grid.ofRows
private theorem box36647_10_gram74_run0_eq : (box36647_10_gram73_left.bind (run row36647Orientation.signs 8 0x3210319793859184537432749864865472548154715474924382937295417120821085a692a682a642a6a48680658194a98491848564865472549154815470838742804185a682a642a681a67495a465a16586948594986495648654)) = box36647_10_gram74_run0 := by decide +kernel

private def box36647_10_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram74_run0.bind (run row36647Orientation.signs 8 0x3210319793859184537432749864865472548154715474924382937295417120821085a692a682a642a6a48680658194a98491848564865472549154815470838742804185a682a642a681a6))).map Grid.toRows)
private def box36647_10_gram74_run8 : Option (Grid 11) := box36647_10_gram74_run8Rows.map Grid.ofRows
private theorem box36647_10_gram74_run8_eq : (box36647_10_gram74_run0.bind (run row36647Orientation.signs 8 0x3210319793859184537432749864865472548154715474924382937295417120821085a692a682a642a6a48680658194a98491848564865472549154815470838742804185a682a642a681a6)) = box36647_10_gram74_run8 := by decide +kernel

private def box36647_10_gram74_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram74_run8.bind (run row36647Orientation.signs 8 0x3210319793859184537432749864865472548154715474924382937295417120821085a692a682a642a6a48680658194a98491848564865472549154))).map Grid.toRows)
private def box36647_10_gram74_run16 : Option (Grid 11) := box36647_10_gram74_run16Rows.map Grid.ofRows
private theorem box36647_10_gram74_run16_eq : (box36647_10_gram74_run8.bind (run row36647Orientation.signs 8 0x3210319793859184537432749864865472548154715474924382937295417120821085a692a682a642a6a48680658194a98491848564865472549154)) = box36647_10_gram74_run16 := by decide +kernel

private def box36647_10_gram74_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram74_run16.bind (run row36647Orientation.signs 8 0x3210319793859184537432749864865472548154715474924382937295417120821085a692a682a642a6a486))).map Grid.toRows)
private def box36647_10_gram74_run24 : Option (Grid 11) := box36647_10_gram74_run24Rows.map Grid.ofRows
private theorem box36647_10_gram74_run24_eq : (box36647_10_gram74_run16.bind (run row36647Orientation.signs 8 0x3210319793859184537432749864865472548154715474924382937295417120821085a692a682a642a6a486)) = box36647_10_gram74_run24 := by decide +kernel

private def box36647_10_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram74_run24.bind (run row36647Orientation.signs 8 0x32103197938591845374327498648654725481547154749243829372))).map Grid.toRows)
private def box36647_10_gram74_run32 : Option (Grid 11) := box36647_10_gram74_run32Rows.map Grid.ofRows
private theorem box36647_10_gram74_run32_eq : (box36647_10_gram74_run24.bind (run row36647Orientation.signs 8 0x32103197938591845374327498648654725481547154749243829372)) = box36647_10_gram74_run32 := by decide +kernel

private def box36647_10_gram74_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram74_run32.bind (run row36647Orientation.signs 6 0x321031979385918453743274))).map Grid.toRows)
private def box36647_10_gram74_run40 : Option (Grid 11) := box36647_10_gram74_run40Rows.map Grid.ofRows
private theorem box36647_10_gram74_run40_eq : (box36647_10_gram74_run32.bind (run row36647Orientation.signs 6 0x321031979385918453743274)) = box36647_10_gram74_run40 := by decide +kernel

private theorem box36647_10_gram74_run : box36647_10_gram73_left.bind (run row36647Orientation.signs 46 0x3210319793859184537432749864865472548154715474924382937295417120821085a692a682a642a6a48680658194a98491848564865472549154815470838742804185a682a642a681a67495a465a16586948594986495648654) = box36647_10_gram74_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x3210319793859184537432749864865472548154715474924382937295417120821085a692a682a642a6a48680658194a98491848564865472549154815470838742804185a682a642a681a67495a465a16586948594986495648654 box36647_10_gram74_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x3210319793859184537432749864865472548154715474924382937295417120821085a692a682a642a6a48680658194a98491848564865472549154815470838742804185a682a642a681a6 box36647_10_gram74_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x3210319793859184537432749864865472548154715474924382937295417120821085a692a682a642a6a48680658194a98491848564865472549154 box36647_10_gram74_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x3210319793859184537432749864865472548154715474924382937295417120821085a692a682a642a6a486 box36647_10_gram74_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x32103197938591845374327498648654725481547154749243829372 box36647_10_gram74_run32_eq (box36647_10_gram74_run40_eq)))))

def box36647_10_gram74 : Tree 11 := .close 46 0x3210319793859184537432749864865472548154715474924382937295417120821085a692a682a642a6a48680658194a98491848564865472549154815470838742804185a682a642a681a67495a465a16586948594986495648654
private theorem box36647_10_gram74_checked : box36647_10_gram74.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram73_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram74_run (by decide +kernel)

private def box36647_10_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram73_right.bind (run row36647Orientation.signs 8 0x437174514351534171203120539732747254715470839382438287428021821082a681a621a674954265a16580658194986495648564916486546154))).map Grid.toRows)
private def box36647_10_gram75_run0 : Option (Grid 11) := box36647_10_gram75_run0Rows.map Grid.ofRows
private theorem box36647_10_gram75_run0_eq : (box36647_10_gram73_right.bind (run row36647Orientation.signs 8 0x437174514351534171203120539732747254715470839382438287428021821082a681a621a674954265a16580658194986495648564916486546154)) = box36647_10_gram75_run0 := by decide +kernel

private def box36647_10_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram75_run0.bind (run row36647Orientation.signs 8 0x437174514351534171203120539732747254715470839382438287428021821082a681a621a674954265a165))).map Grid.toRows)
private def box36647_10_gram75_run8 : Option (Grid 11) := box36647_10_gram75_run8Rows.map Grid.ofRows
private theorem box36647_10_gram75_run8_eq : (box36647_10_gram75_run0.bind (run row36647Orientation.signs 8 0x437174514351534171203120539732747254715470839382438287428021821082a681a621a674954265a165)) = box36647_10_gram75_run8 := by decide +kernel

private def box36647_10_gram75_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram75_run8.bind (run row36647Orientation.signs 8 0x43717451435153417120312053973274725471547083938243828742))).map Grid.toRows)
private def box36647_10_gram75_run16 : Option (Grid 11) := box36647_10_gram75_run16Rows.map Grid.ofRows
private theorem box36647_10_gram75_run16_eq : (box36647_10_gram75_run8.bind (run row36647Orientation.signs 8 0x43717451435153417120312053973274725471547083938243828742)) = box36647_10_gram75_run16 := by decide +kernel

private def box36647_10_gram75_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram75_run16.bind (run row36647Orientation.signs 6 0x437174514351534171203120))).map Grid.toRows)
private def box36647_10_gram75_run24 : Option (Grid 11) := box36647_10_gram75_run24Rows.map Grid.ofRows
private theorem box36647_10_gram75_run24_eq : (box36647_10_gram75_run16.bind (run row36647Orientation.signs 6 0x437174514351534171203120)) = box36647_10_gram75_run24 := by decide +kernel

private theorem box36647_10_gram75_run : box36647_10_gram73_right.bind (run row36647Orientation.signs 30 0x437174514351534171203120539732747254715470839382438287428021821082a681a621a674954265a16580658194986495648564916486546154) = box36647_10_gram75_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x437174514351534171203120539732747254715470839382438287428021821082a681a621a674954265a16580658194986495648564916486546154 box36647_10_gram75_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x437174514351534171203120539732747254715470839382438287428021821082a681a621a674954265a165 box36647_10_gram75_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x43717451435153417120312053973274725471547083938243828742 box36647_10_gram75_run16_eq (box36647_10_gram75_run24_eq)))

def box36647_10_gram75 : Tree 11 := .close 30 0x437174514351534171203120539732747254715470839382438287428021821082a681a621a674954265a16580658194986495648564916486546154
private theorem box36647_10_gram75_checked : box36647_10_gram75.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram73_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram75_run (by decide +kernel)

def box36647_10_gram73 : Tree 11 := .split 21 0x85a6865485a6865485a686546052506185a686549254915460524051502185a642652165956461544251 4 6 (-186420925855644) box36647_10_gram74 box36647_10_gram75
private theorem box36647_10_gram73_checked : box36647_10_gram73.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram72_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram73_run box36647_10_gram73_left_eq box36647_10_gram73_right_eq box36647_10_gram74_checked box36647_10_gram75_checked

private def box36647_10_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram72_right.bind (run row36647Orientation.signs 8 0x8654804185a6865491544051502185a681a64265a1652165956461544251))).map Grid.toRows)
private def box36647_10_gram76_run0 : Option (Grid 11) := box36647_10_gram76_run0Rows.map Grid.ofRows
private theorem box36647_10_gram76_run0_eq : (box36647_10_gram72_right.bind (run row36647Orientation.signs 8 0x8654804185a6865491544051502185a681a64265a1652165956461544251)) = box36647_10_gram76_run0 := by decide +kernel

private def box36647_10_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram76_run0.bind (run row36647Orientation.signs 7 0x8654804185a68654915440515021))).map Grid.toRows)
private def box36647_10_gram76_run8 : Option (Grid 11) := box36647_10_gram76_run8Rows.map Grid.ofRows
private theorem box36647_10_gram76_run8_eq : (box36647_10_gram76_run0.bind (run row36647Orientation.signs 7 0x8654804185a68654915440515021)) = box36647_10_gram76_run8 := by decide +kernel

private theorem box36647_10_gram76_run : box36647_10_gram72_right.bind (run row36647Orientation.signs 15 0x8654804185a6865491544051502185a681a64265a1652165956461544251) = box36647_10_gram76_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x8654804185a6865491544051502185a681a64265a1652165956461544251 box36647_10_gram76_run0_eq (box36647_10_gram76_run8_eq)

private def box36647_10_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram76_run8 0 0 4 6 (-186420925855644) false).map Grid.toRows)
private def box36647_10_gram76_left : Option (Grid 11) := box36647_10_gram76_leftRows.map Grid.ofRows
private theorem box36647_10_gram76_left_eq : splitChild? row36647Orientation.signs box36647_10_gram76_run8 0 0 4 6 (-186420925855644) false = box36647_10_gram76_left := by decide +kernel

private def box36647_10_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram76_run8 0 0 4 6 (-186420925855644) true).map Grid.toRows)
private def box36647_10_gram76_right : Option (Grid 11) := box36647_10_gram76_rightRows.map Grid.ofRows
private theorem box36647_10_gram76_right_eq : splitChild? row36647Orientation.signs box36647_10_gram76_run8 0 0 4 6 (-186420925855644) true = box36647_10_gram76_right := by decide +kernel

private def box36647_10_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram76_left.bind (run row36647Orientation.signs 8 0x9465957474927451712072547154708374928742804182a6819492547254915481544051502185a681a674952165869495646154))).map Grid.toRows)
private def box36647_10_gram77_run0 : Option (Grid 11) := box36647_10_gram77_run0Rows.map Grid.ofRows
private theorem box36647_10_gram77_run0_eq : (box36647_10_gram76_left.bind (run row36647Orientation.signs 8 0x9465957474927451712072547154708374928742804182a6819492547254915481544051502185a681a674952165869495646154)) = box36647_10_gram77_run0 := by decide +kernel

private def box36647_10_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram77_run0.bind (run row36647Orientation.signs 8 0x9465957474927451712072547154708374928742804182a6819492547254915481544051))).map Grid.toRows)
private def box36647_10_gram77_run8 : Option (Grid 11) := box36647_10_gram77_run8Rows.map Grid.ofRows
private theorem box36647_10_gram77_run8_eq : (box36647_10_gram77_run0.bind (run row36647Orientation.signs 8 0x9465957474927451712072547154708374928742804182a6819492547254915481544051)) = box36647_10_gram77_run8 := by decide +kernel

private def box36647_10_gram77_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram77_run8.bind (run row36647Orientation.signs 8 0x9465957474927451712072547154708374928742))).map Grid.toRows)
private def box36647_10_gram77_run16 : Option (Grid 11) := box36647_10_gram77_run16Rows.map Grid.ofRows
private theorem box36647_10_gram77_run16_eq : (box36647_10_gram77_run8.bind (run row36647Orientation.signs 8 0x9465957474927451712072547154708374928742)) = box36647_10_gram77_run16 := by decide +kernel

private def box36647_10_gram77_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram77_run16.bind (run row36647Orientation.signs 2 0x94659574))).map Grid.toRows)
private def box36647_10_gram77_run24 : Option (Grid 11) := box36647_10_gram77_run24Rows.map Grid.ofRows
private theorem box36647_10_gram77_run24_eq : (box36647_10_gram77_run16.bind (run row36647Orientation.signs 2 0x94659574)) = box36647_10_gram77_run24 := by decide +kernel

private theorem box36647_10_gram77_run : box36647_10_gram76_left.bind (run row36647Orientation.signs 26 0x9465957474927451712072547154708374928742804182a6819492547254915481544051502185a681a674952165869495646154) = box36647_10_gram77_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x9465957474927451712072547154708374928742804182a6819492547254915481544051502185a681a674952165869495646154 box36647_10_gram77_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x9465957474927451712072547154708374928742804182a6819492547254915481544051 box36647_10_gram77_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x9465957474927451712072547154708374928742 box36647_10_gram77_run16_eq (box36647_10_gram77_run24_eq)))

def box36647_10_gram77 : Tree 11 := .close 26 0x9465957474927451712072547154708374928742804182a6819492547254915481544051502185a681a674952165869495646154
private theorem box36647_10_gram77_checked : box36647_10_gram77.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram76_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram77_run (by decide +kernel)

private def box36647_10_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram76_right.bind (run row36647Orientation.signs 8 0x7042407174514051712050977254715490547054708387424051904180415021821082a681a621a674954265a16581949864956491646154))).map Grid.toRows)
private def box36647_10_gram78_run0 : Option (Grid 11) := box36647_10_gram78_run0Rows.map Grid.ofRows
private theorem box36647_10_gram78_run0_eq : (box36647_10_gram76_right.bind (run row36647Orientation.signs 8 0x7042407174514051712050977254715490547054708387424051904180415021821082a681a621a674954265a16581949864956491646154)) = box36647_10_gram78_run0 := by decide +kernel

private def box36647_10_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram78_run0.bind (run row36647Orientation.signs 8 0x7042407174514051712050977254715490547054708387424051904180415021821082a681a621a6))).map Grid.toRows)
private def box36647_10_gram78_run8 : Option (Grid 11) := box36647_10_gram78_run8Rows.map Grid.ofRows
private theorem box36647_10_gram78_run8_eq : (box36647_10_gram78_run0.bind (run row36647Orientation.signs 8 0x7042407174514051712050977254715490547054708387424051904180415021821082a681a621a6)) = box36647_10_gram78_run8 := by decide +kernel

private def box36647_10_gram78_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram78_run8.bind (run row36647Orientation.signs 8 0x704240717451405171205097725471549054705470838742))).map Grid.toRows)
private def box36647_10_gram78_run16 : Option (Grid 11) := box36647_10_gram78_run16Rows.map Grid.ofRows
private theorem box36647_10_gram78_run16_eq : (box36647_10_gram78_run8.bind (run row36647Orientation.signs 8 0x704240717451405171205097725471549054705470838742)) = box36647_10_gram78_run16 := by decide +kernel

private def box36647_10_gram78_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram78_run16.bind (run row36647Orientation.signs 4 0x7042407174514051))).map Grid.toRows)
private def box36647_10_gram78_run24 : Option (Grid 11) := box36647_10_gram78_run24Rows.map Grid.ofRows
private theorem box36647_10_gram78_run24_eq : (box36647_10_gram78_run16.bind (run row36647Orientation.signs 4 0x7042407174514051)) = box36647_10_gram78_run24 := by decide +kernel

private theorem box36647_10_gram78_run : box36647_10_gram76_right.bind (run row36647Orientation.signs 28 0x7042407174514051712050977254715490547054708387424051904180415021821082a681a621a674954265a16581949864956491646154) = box36647_10_gram78_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x7042407174514051712050977254715490547054708387424051904180415021821082a681a621a674954265a16581949864956491646154 box36647_10_gram78_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x7042407174514051712050977254715490547054708387424051904180415021821082a681a621a6 box36647_10_gram78_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x704240717451405171205097725471549054705470838742 box36647_10_gram78_run16_eq (box36647_10_gram78_run24_eq)))

def box36647_10_gram78 : Tree 11 := .close 28 0x7042407174514051712050977254715490547054708387424051904180415021821082a681a621a674954265a16581949864956491646154
private theorem box36647_10_gram78_checked : box36647_10_gram78.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram76_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram78_run (by decide +kernel)

def box36647_10_gram76 : Tree 11 := .split 15 0x8654804185a6865491544051502185a681a64265a1652165956461544251 4 6 (-186420925855644) box36647_10_gram77 box36647_10_gram78
private theorem box36647_10_gram76_checked : box36647_10_gram76.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram72_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram76_run box36647_10_gram76_left_eq box36647_10_gram76_right_eq box36647_10_gram77_checked box36647_10_gram78_checked

def box36647_10_gram72 : Tree 11 := .split 8 0x3210312086a4a465a265216561546152 4 5 (36117040247763) box36647_10_gram73 box36647_10_gram76
private theorem box36647_10_gram72_checked : box36647_10_gram72.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram64_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram72_run box36647_10_gram72_left_eq box36647_10_gram72_right_eq box36647_10_gram73_checked box36647_10_gram76_checked

def box36647_10_gram64 : Tree 11 := .split 5 0x43a8a465a49686946194 5 6 (86218335450390) box36647_10_gram65 box36647_10_gram72
private theorem box36647_10_gram64_checked : box36647_10_gram64.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram63_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram64_run box36647_10_gram64_left_eq box36647_10_gram64_right_eq box36647_10_gram65_checked box36647_10_gram72_checked

private def box36647_10_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram63_right.bind (run row36647Orientation.signs 8 0x3210312043a82154a452426521656194))).map Grid.toRows)
private def box36647_10_gram79_run0 : Option (Grid 11) := box36647_10_gram79_run0Rows.map Grid.ofRows
private theorem box36647_10_gram79_run0_eq : (box36647_10_gram63_right.bind (run row36647Orientation.signs 8 0x3210312043a82154a452426521656194)) = box36647_10_gram79_run0 := by decide +kernel

private theorem box36647_10_gram79_run : box36647_10_gram63_right.bind (run row36647Orientation.signs 8 0x3210312043a82154a452426521656194) = box36647_10_gram79_run0 :=
  box36647_10_gram79_run0_eq

private def box36647_10_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram79_run0 0 0 5 6 (86218335450390) false).map Grid.toRows)
private def box36647_10_gram79_left : Option (Grid 11) := box36647_10_gram79_leftRows.map Grid.ofRows
private theorem box36647_10_gram79_left_eq : splitChild? row36647Orientation.signs box36647_10_gram79_run0 0 0 5 6 (86218335450390) false = box36647_10_gram79_left := by decide +kernel

private def box36647_10_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram79_run0 0 0 5 6 (86218335450390) true).map Grid.toRows)
private def box36647_10_gram79_right : Option (Grid 11) := box36647_10_gram79_rightRows.map Grid.ofRows
private theorem box36647_10_gram79_right_eq : splitChild? row36647Orientation.signs box36647_10_gram79_run0 0 0 5 6 (86218335450390) true = box36647_10_gram79_right := by decide +kernel

private def box36647_10_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram79_left.bind (run row36647Orientation.signs 8 0x92545021a26542652165956461546152))).map Grid.toRows)
private def box36647_10_gram80_run0 : Option (Grid 11) := box36647_10_gram80_run0Rows.map Grid.ofRows
private theorem box36647_10_gram80_run0_eq : (box36647_10_gram79_left.bind (run row36647Orientation.signs 8 0x92545021a26542652165956461546152)) = box36647_10_gram80_run0 := by decide +kernel

private theorem box36647_10_gram80_run : box36647_10_gram79_left.bind (run row36647Orientation.signs 8 0x92545021a26542652165956461546152) = box36647_10_gram80_run0 :=
  box36647_10_gram80_run0_eq

private def box36647_10_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram80_run0 0 0 4 5 (36117040247763) false).map Grid.toRows)
private def box36647_10_gram80_left : Option (Grid 11) := box36647_10_gram80_leftRows.map Grid.ofRows
private theorem box36647_10_gram80_left_eq : splitChild? row36647Orientation.signs box36647_10_gram80_run0 0 0 4 5 (36117040247763) false = box36647_10_gram80_left := by decide +kernel

private def box36647_10_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram80_run0 0 0 4 5 (36117040247763) true).map Grid.toRows)
private def box36647_10_gram80_right : Option (Grid 11) := box36647_10_gram80_rightRows.map Grid.ofRows
private theorem box36647_10_gram80_right_eq : splitChild? row36647Orientation.signs box36647_10_gram80_run0 0 0 4 5 (36117040247763) true = box36647_10_gram80_right := by decide +kernel

private def box36647_10_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram80_left.bind (run row36647Orientation.signs 8 0x72107254715470547083749280928742904182a980a992a682a680658694a984a964986472547492a062a4526452605286a140519041502192a64265a16521658194a984a96498649164725461547492a452645242514051))).map Grid.toRows)
private def box36647_10_gram81_run0 : Option (Grid 11) := box36647_10_gram81_run0Rows.map Grid.ofRows
private theorem box36647_10_gram81_run0_eq : (box36647_10_gram80_left.bind (run row36647Orientation.signs 8 0x72107254715470547083749280928742904182a980a992a682a680658694a984a964986472547492a062a4526452605286a140519041502192a64265a16521658194a984a96498649164725461547492a452645242514051)) = box36647_10_gram81_run0 := by decide +kernel

private def box36647_10_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram81_run0.bind (run row36647Orientation.signs 8 0x72107254715470547083749280928742904182a980a992a682a680658694a984a964986472547492a062a4526452605286a140519041502192a64265a16521658194a984a9649864))).map Grid.toRows)
private def box36647_10_gram81_run8 : Option (Grid 11) := box36647_10_gram81_run8Rows.map Grid.ofRows
private theorem box36647_10_gram81_run8_eq : (box36647_10_gram81_run0.bind (run row36647Orientation.signs 8 0x72107254715470547083749280928742904182a980a992a682a680658694a984a964986472547492a062a4526452605286a140519041502192a64265a16521658194a984a9649864)) = box36647_10_gram81_run8 := by decide +kernel

private def box36647_10_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram81_run8.bind (run row36647Orientation.signs 8 0x72107254715470547083749280928742904182a980a992a682a680658694a984a964986472547492a062a4526452605286a1405190415021))).map Grid.toRows)
private def box36647_10_gram81_run16 : Option (Grid 11) := box36647_10_gram81_run16Rows.map Grid.ofRows
private theorem box36647_10_gram81_run16_eq : (box36647_10_gram81_run8.bind (run row36647Orientation.signs 8 0x72107254715470547083749280928742904182a980a992a682a680658694a984a964986472547492a062a4526452605286a1405190415021)) = box36647_10_gram81_run16 := by decide +kernel

private def box36647_10_gram81_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram81_run16.bind (run row36647Orientation.signs 8 0x72107254715470547083749280928742904182a980a992a682a680658694a984a964986472547492))).map Grid.toRows)
private def box36647_10_gram81_run24 : Option (Grid 11) := box36647_10_gram81_run24Rows.map Grid.ofRows
private theorem box36647_10_gram81_run24_eq : (box36647_10_gram81_run16.bind (run row36647Orientation.signs 8 0x72107254715470547083749280928742904182a980a992a682a680658694a984a964986472547492)) = box36647_10_gram81_run24 := by decide +kernel

private def box36647_10_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram81_run24.bind (run row36647Orientation.signs 8 0x72107254715470547083749280928742904182a980a992a6))).map Grid.toRows)
private def box36647_10_gram81_run32 : Option (Grid 11) := box36647_10_gram81_run32Rows.map Grid.ofRows
private theorem box36647_10_gram81_run32_eq : (box36647_10_gram81_run24.bind (run row36647Orientation.signs 8 0x72107254715470547083749280928742904182a980a992a6)) = box36647_10_gram81_run32 := by decide +kernel

private def box36647_10_gram81_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram81_run32.bind (run row36647Orientation.signs 4 0x7210725471547054))).map Grid.toRows)
private def box36647_10_gram81_run40 : Option (Grid 11) := box36647_10_gram81_run40Rows.map Grid.ofRows
private theorem box36647_10_gram81_run40_eq : (box36647_10_gram81_run32.bind (run row36647Orientation.signs 4 0x7210725471547054)) = box36647_10_gram81_run40 := by decide +kernel

private theorem box36647_10_gram81_run : box36647_10_gram80_left.bind (run row36647Orientation.signs 44 0x72107254715470547083749280928742904182a980a992a682a680658694a984a964986472547492a062a4526452605286a140519041502192a64265a16521658194a984a96498649164725461547492a452645242514051) = box36647_10_gram81_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0x72107254715470547083749280928742904182a980a992a682a680658694a984a964986472547492a062a4526452605286a140519041502192a64265a16521658194a984a96498649164725461547492a452645242514051 box36647_10_gram81_run0_eq (run_from_eq row36647Orientation.signs 8 28 0x72107254715470547083749280928742904182a980a992a682a680658694a984a964986472547492a062a4526452605286a140519041502192a64265a16521658194a984a9649864 box36647_10_gram81_run8_eq (run_from_eq row36647Orientation.signs 8 20 0x72107254715470547083749280928742904182a980a992a682a680658694a984a964986472547492a062a4526452605286a1405190415021 box36647_10_gram81_run16_eq (run_from_eq row36647Orientation.signs 8 12 0x72107254715470547083749280928742904182a980a992a682a680658694a984a964986472547492 box36647_10_gram81_run24_eq (run_from_eq row36647Orientation.signs 8 4 0x72107254715470547083749280928742904182a980a992a6 box36647_10_gram81_run32_eq (box36647_10_gram81_run40_eq)))))

def box36647_10_gram81 : Tree 11 := .close 44 0x72107254715470547083749280928742904182a980a992a682a680658694a984a964986472547492a062a4526452605286a140519041502192a64265a16521658194a984a96498649164725461547492a452645242514051
private theorem box36647_10_gram81_checked : box36647_10_gram81.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram80_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram81_run (by decide +kernel)

private def box36647_10_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram80_right.bind (run row36647Orientation.signs 5 0x52414265546242516541))).map Grid.toRows)
private def box36647_10_gram82_run0 : Option (Grid 11) := box36647_10_gram82_run0Rows.map Grid.ofRows
private theorem box36647_10_gram82_run0_eq : (box36647_10_gram80_right.bind (run row36647Orientation.signs 5 0x52414265546242516541)) = box36647_10_gram82_run0 := by decide +kernel

private theorem box36647_10_gram82_run : box36647_10_gram80_right.bind (run row36647Orientation.signs 5 0x52414265546242516541) = box36647_10_gram82_run0 :=
  box36647_10_gram82_run0_eq

def box36647_10_gram82 : Tree 11 := .close 5 0x52414265546242516541
private theorem box36647_10_gram82_checked : box36647_10_gram82.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram80_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram82_run (by decide +kernel)

def box36647_10_gram80 : Tree 11 := .split 8 0x92545021a26542652165956461546152 4 5 (36117040247763) box36647_10_gram81 box36647_10_gram82
private theorem box36647_10_gram80_checked : box36647_10_gram80.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram79_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram80_run box36647_10_gram80_left_eq box36647_10_gram80_right_eq box36647_10_gram81_checked box36647_10_gram82_checked

private def box36647_10_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram79_right.bind (run row36647Orientation.signs 8 0x40737043749243824372407270427451405182307120509782a6869432749254725471547083749243826452874286a1425195419041821082a681a64265a165806586949564916492547254615474926452605286a185615461506140519541502185a621a6a165869481949164925461546452605286a19541502121a6a2654265a165819498649164615464526152))).map Grid.toRows)
private def box36647_10_gram83_run0 : Option (Grid 11) := box36647_10_gram83_run0Rows.map Grid.ofRows
private theorem box36647_10_gram83_run0_eq : (box36647_10_gram79_right.bind (run row36647Orientation.signs 8 0x40737043749243824372407270427451405182307120509782a6869432749254725471547083749243826452874286a1425195419041821082a681a64265a165806586949564916492547254615474926452605286a185615461506140519541502185a621a6a165869481949164925461546452605286a19541502121a6a2654265a165819498649164615464526152)) = box36647_10_gram83_run0 := by decide +kernel

private def box36647_10_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram83_run0.bind (run row36647Orientation.signs 8 0x40737043749243824372407270427451405182307120509782a6869432749254725471547083749243826452874286a1425195419041821082a681a64265a165806586949564916492547254615474926452605286a185615461506140519541502185a621a6a165869481949164925461546452605286a19541502121a6a265))).map Grid.toRows)
private def box36647_10_gram83_run8 : Option (Grid 11) := box36647_10_gram83_run8Rows.map Grid.ofRows
private theorem box36647_10_gram83_run8_eq : (box36647_10_gram83_run0.bind (run row36647Orientation.signs 8 0x40737043749243824372407270427451405182307120509782a6869432749254725471547083749243826452874286a1425195419041821082a681a64265a165806586949564916492547254615474926452605286a185615461506140519541502185a621a6a165869481949164925461546452605286a19541502121a6a265)) = box36647_10_gram83_run8 := by decide +kernel

private def box36647_10_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram83_run8.bind (run row36647Orientation.signs 8 0x40737043749243824372407270427451405182307120509782a6869432749254725471547083749243826452874286a1425195419041821082a681a64265a165806586949564916492547254615474926452605286a185615461506140519541502185a621a6a1658694819491649254))).map Grid.toRows)
private def box36647_10_gram83_run16 : Option (Grid 11) := box36647_10_gram83_run16Rows.map Grid.ofRows
private theorem box36647_10_gram83_run16_eq : (box36647_10_gram83_run8.bind (run row36647Orientation.signs 8 0x40737043749243824372407270427451405182307120509782a6869432749254725471547083749243826452874286a1425195419041821082a681a64265a165806586949564916492547254615474926452605286a185615461506140519541502185a621a6a1658694819491649254)) = box36647_10_gram83_run16 := by decide +kernel

private def box36647_10_gram83_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram83_run16.bind (run row36647Orientation.signs 8 0x40737043749243824372407270427451405182307120509782a6869432749254725471547083749243826452874286a1425195419041821082a681a64265a165806586949564916492547254615474926452605286a185615461506140519541))).map Grid.toRows)
private def box36647_10_gram83_run24 : Option (Grid 11) := box36647_10_gram83_run24Rows.map Grid.ofRows
private theorem box36647_10_gram83_run24_eq : (box36647_10_gram83_run16.bind (run row36647Orientation.signs 8 0x40737043749243824372407270427451405182307120509782a6869432749254725471547083749243826452874286a1425195419041821082a681a64265a165806586949564916492547254615474926452605286a185615461506140519541)) = box36647_10_gram83_run24 := by decide +kernel

private def box36647_10_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram83_run24.bind (run row36647Orientation.signs 8 0x40737043749243824372407270427451405182307120509782a6869432749254725471547083749243826452874286a1425195419041821082a681a64265a16580658694956491649254725461547492))).map Grid.toRows)
private def box36647_10_gram83_run32 : Option (Grid 11) := box36647_10_gram83_run32Rows.map Grid.ofRows
private theorem box36647_10_gram83_run32_eq : (box36647_10_gram83_run24.bind (run row36647Orientation.signs 8 0x40737043749243824372407270427451405182307120509782a6869432749254725471547083749243826452874286a1425195419041821082a681a64265a16580658694956491649254725461547492)) = box36647_10_gram83_run32 := by decide +kernel

private def box36647_10_gram83_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram83_run32.bind (run row36647Orientation.signs 8 0x40737043749243824372407270427451405182307120509782a6869432749254725471547083749243826452874286a1425195419041821082a681a64265a165))).map Grid.toRows)
private def box36647_10_gram83_run40 : Option (Grid 11) := box36647_10_gram83_run40Rows.map Grid.ofRows
private theorem box36647_10_gram83_run40_eq : (box36647_10_gram83_run32.bind (run row36647Orientation.signs 8 0x40737043749243824372407270427451405182307120509782a6869432749254725471547083749243826452874286a1425195419041821082a681a64265a165)) = box36647_10_gram83_run40 := by decide +kernel

private def box36647_10_gram83_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram83_run40.bind (run row36647Orientation.signs 8 0x40737043749243824372407270427451405182307120509782a6869432749254725471547083749243826452874286a1))).map Grid.toRows)
private def box36647_10_gram83_run48 : Option (Grid 11) := box36647_10_gram83_run48Rows.map Grid.ofRows
private theorem box36647_10_gram83_run48_eq : (box36647_10_gram83_run40.bind (run row36647Orientation.signs 8 0x40737043749243824372407270427451405182307120509782a6869432749254725471547083749243826452874286a1)) = box36647_10_gram83_run48 := by decide +kernel

private def box36647_10_gram83_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram83_run48.bind (run row36647Orientation.signs 8 0x40737043749243824372407270427451405182307120509782a6869432749254))).map Grid.toRows)
private def box36647_10_gram83_run56 : Option (Grid 11) := box36647_10_gram83_run56Rows.map Grid.ofRows
private theorem box36647_10_gram83_run56_eq : (box36647_10_gram83_run48.bind (run row36647Orientation.signs 8 0x40737043749243824372407270427451405182307120509782a6869432749254)) = box36647_10_gram83_run56 := by decide +kernel

private def box36647_10_gram83_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram83_run56.bind (run row36647Orientation.signs 8 0x40737043749243824372407270427451))).map Grid.toRows)
private def box36647_10_gram83_run64 : Option (Grid 11) := box36647_10_gram83_run64Rows.map Grid.ofRows
private theorem box36647_10_gram83_run64_eq : (box36647_10_gram83_run56.bind (run row36647Orientation.signs 8 0x40737043749243824372407270427451)) = box36647_10_gram83_run64 := by decide +kernel

private theorem box36647_10_gram83_run : box36647_10_gram79_right.bind (run row36647Orientation.signs 72 0x40737043749243824372407270427451405182307120509782a6869432749254725471547083749243826452874286a1425195419041821082a681a64265a165806586949564916492547254615474926452605286a185615461506140519541502185a621a6a165869481949164925461546452605286a19541502121a6a2654265a165819498649164615464526152) = box36647_10_gram83_run64 :=
  run_from_eq row36647Orientation.signs 8 64 0x40737043749243824372407270427451405182307120509782a6869432749254725471547083749243826452874286a1425195419041821082a681a64265a165806586949564916492547254615474926452605286a185615461506140519541502185a621a6a165869481949164925461546452605286a19541502121a6a2654265a165819498649164615464526152 box36647_10_gram83_run0_eq (run_from_eq row36647Orientation.signs 8 56 0x40737043749243824372407270427451405182307120509782a6869432749254725471547083749243826452874286a1425195419041821082a681a64265a165806586949564916492547254615474926452605286a185615461506140519541502185a621a6a165869481949164925461546452605286a19541502121a6a265 box36647_10_gram83_run8_eq (run_from_eq row36647Orientation.signs 8 48 0x40737043749243824372407270427451405182307120509782a6869432749254725471547083749243826452874286a1425195419041821082a681a64265a165806586949564916492547254615474926452605286a185615461506140519541502185a621a6a1658694819491649254 box36647_10_gram83_run16_eq (run_from_eq row36647Orientation.signs 8 40 0x40737043749243824372407270427451405182307120509782a6869432749254725471547083749243826452874286a1425195419041821082a681a64265a165806586949564916492547254615474926452605286a185615461506140519541 box36647_10_gram83_run24_eq (run_from_eq row36647Orientation.signs 8 32 0x40737043749243824372407270427451405182307120509782a6869432749254725471547083749243826452874286a1425195419041821082a681a64265a16580658694956491649254725461547492 box36647_10_gram83_run32_eq (run_from_eq row36647Orientation.signs 8 24 0x40737043749243824372407270427451405182307120509782a6869432749254725471547083749243826452874286a1425195419041821082a681a64265a165 box36647_10_gram83_run40_eq (run_from_eq row36647Orientation.signs 8 16 0x40737043749243824372407270427451405182307120509782a6869432749254725471547083749243826452874286a1 box36647_10_gram83_run48_eq (run_from_eq row36647Orientation.signs 8 8 0x40737043749243824372407270427451405182307120509782a6869432749254 box36647_10_gram83_run56_eq (box36647_10_gram83_run64_eq))))))))

def box36647_10_gram83 : Tree 11 := .close 72 0x40737043749243824372407270427451405182307120509782a6869432749254725471547083749243826452874286a1425195419041821082a681a64265a165806586949564916492547254615474926452605286a185615461506140519541502185a621a6a165869481949164925461546452605286a19541502121a6a2654265a165819498649164615464526152
private theorem box36647_10_gram83_checked : box36647_10_gram83.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram79_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram83_run (by decide +kernel)

def box36647_10_gram79 : Tree 11 := .split 8 0x3210312043a82154a452426521656194 5 6 (86218335450390) box36647_10_gram80 box36647_10_gram83
private theorem box36647_10_gram79_checked : box36647_10_gram79.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram63_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram79_run box36647_10_gram79_left_eq box36647_10_gram79_right_eq box36647_10_gram80_checked box36647_10_gram83_checked

def box36647_10_gram63 : Tree 11 := .split 9 0x4251216561949154615221a6619495649154 4 6 (-173895602054987) box36647_10_gram64 box36647_10_gram79
theorem box36647_10_gram63_checked : box36647_10_gram63.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram51_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram63_run box36647_10_gram63_left_eq box36647_10_gram63_right_eq box36647_10_gram64_checked box36647_10_gram79_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
