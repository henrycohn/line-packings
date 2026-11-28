module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

/-! # Gram checks for row 36647 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_9_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram663_right.bind (run row36647Orientation.signs 8 0x40512150915495415041a45140515041))).map Grid.toRows)
private def box36647_9_gram707_run0 : Option (Grid 11) := box36647_9_gram707_run0Rows.map Grid.ofRows
private theorem box36647_9_gram707_run0_eq : (box36647_9_gram663_right.bind (run row36647Orientation.signs 8 0x40512150915495415041a45140515041)) = box36647_9_gram707_run0 := by decide +kernel

private theorem box36647_9_gram707_run : box36647_9_gram663_right.bind (run row36647Orientation.signs 8 0x40512150915495415041a45140515041) = box36647_9_gram707_run0 :=
  box36647_9_gram707_run0_eq

private def box36647_9_gram707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram707_run0 0 0 5 6 (148219712155363) false).map Grid.toRows)
private def box36647_9_gram707_left : Option (Grid 11) := box36647_9_gram707_leftRows.map Grid.ofRows
private theorem box36647_9_gram707_left_eq : splitChild? row36647Orientation.signs box36647_9_gram707_run0 0 0 5 6 (148219712155363) false = box36647_9_gram707_left := by decide +kernel

private def box36647_9_gram707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram707_run0 0 0 5 6 (148219712155363) true).map Grid.toRows)
private def box36647_9_gram707_right : Option (Grid 11) := box36647_9_gram707_rightRows.map Grid.ofRows
private theorem box36647_9_gram707_right_eq : splitChild? row36647Orientation.signs box36647_9_gram707_run0 0 0 5 6 (148219712155363) true = box36647_9_gram707_right := by decide +kernel

private def box36647_9_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram707_left.bind (run row36647Orientation.signs 2 0xa2656152))).map Grid.toRows)
private def box36647_9_gram708_run0 : Option (Grid 11) := box36647_9_gram708_run0Rows.map Grid.ofRows
private theorem box36647_9_gram708_run0_eq : (box36647_9_gram707_left.bind (run row36647Orientation.signs 2 0xa2656152)) = box36647_9_gram708_run0 := by decide +kernel

private theorem box36647_9_gram708_run : box36647_9_gram707_left.bind (run row36647Orientation.signs 2 0xa2656152) = box36647_9_gram708_run0 :=
  box36647_9_gram708_run0_eq

private def box36647_9_gram708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram708_run0 0 0 4 6 (-148219712155364) false).map Grid.toRows)
private def box36647_9_gram708_left : Option (Grid 11) := box36647_9_gram708_leftRows.map Grid.ofRows
private theorem box36647_9_gram708_left_eq : splitChild? row36647Orientation.signs box36647_9_gram708_run0 0 0 4 6 (-148219712155364) false = box36647_9_gram708_left := by decide +kernel

private def box36647_9_gram708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram708_run0 0 0 4 6 (-148219712155364) true).map Grid.toRows)
private def box36647_9_gram708_right : Option (Grid 11) := box36647_9_gram708_rightRows.map Grid.ofRows
private theorem box36647_9_gram708_right_eq : splitChild? row36647Orientation.signs box36647_9_gram708_run0 0 0 4 6 (-148219712155364) true = box36647_9_gram708_right := by decide +kernel

private def box36647_9_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram708_left.bind (run row36647Orientation.signs 4 0xa964a49698648654))).map Grid.toRows)
private def box36647_9_gram709_run0 : Option (Grid 11) := box36647_9_gram709_run0Rows.map Grid.ofRows
private theorem box36647_9_gram709_run0_eq : (box36647_9_gram708_left.bind (run row36647Orientation.signs 4 0xa964a49698648654)) = box36647_9_gram709_run0 := by decide +kernel

private theorem box36647_9_gram709_run : box36647_9_gram708_left.bind (run row36647Orientation.signs 4 0xa964a49698648654) = box36647_9_gram709_run0 :=
  box36647_9_gram709_run0_eq

private def box36647_9_gram709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram709_run0 0 0 4 5 (173368048372834) false).map Grid.toRows)
private def box36647_9_gram709_left : Option (Grid 11) := box36647_9_gram709_leftRows.map Grid.ofRows
private theorem box36647_9_gram709_left_eq : splitChild? row36647Orientation.signs box36647_9_gram709_run0 0 0 4 5 (173368048372834) false = box36647_9_gram709_left := by decide +kernel

private def box36647_9_gram709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram709_run0 0 0 4 5 (173368048372834) true).map Grid.toRows)
private def box36647_9_gram709_right : Option (Grid 11) := box36647_9_gram709_rightRows.map Grid.ofRows
private theorem box36647_9_gram709_right_eq : splitChild? row36647Orientation.signs box36647_9_gram709_run0 0 0 4 5 (173368048372834) true = box36647_9_gram709_right := by decide +kernel

private def box36647_9_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram709_left.bind (run row36647Orientation.signs 2 0x91549564))).map Grid.toRows)
private def box36647_9_gram710_run0 : Option (Grid 11) := box36647_9_gram710_run0Rows.map Grid.ofRows
private theorem box36647_9_gram710_run0_eq : (box36647_9_gram709_left.bind (run row36647Orientation.signs 2 0x91549564)) = box36647_9_gram710_run0 := by decide +kernel

private theorem box36647_9_gram710_run : box36647_9_gram709_left.bind (run row36647Orientation.signs 2 0x91549564) = box36647_9_gram710_run0 :=
  box36647_9_gram710_run0_eq

private def box36647_9_gram710_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram710_run0 0 0 5 6 (123071375937892) false).map Grid.toRows)
private def box36647_9_gram710_left : Option (Grid 11) := box36647_9_gram710_leftRows.map Grid.ofRows
private theorem box36647_9_gram710_left_eq : splitChild? row36647Orientation.signs box36647_9_gram710_run0 0 0 5 6 (123071375937892) false = box36647_9_gram710_left := by decide +kernel

private def box36647_9_gram710_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram710_run0 0 0 5 6 (123071375937892) true).map Grid.toRows)
private def box36647_9_gram710_right : Option (Grid 11) := box36647_9_gram710_rightRows.map Grid.ofRows
private theorem box36647_9_gram710_right_eq : splitChild? row36647Orientation.signs box36647_9_gram710_run0 0 0 5 6 (123071375937892) true = box36647_9_gram710_right := by decide +kernel

private def box36647_9_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram710_left.bind (run row36647Orientation.signs 8 0x319663a593756354915495736143438293729562a34292a16391a9619361534142313120321021a963a85397927672a532a491a431a48254438293729562a4526152a34292a1a7917691a961936142513120321021a963a8428532a491a431a46184825471544382a4528542a342a96142513240312081a921a99276428591a476946184825443824372a45298428542a9617451425181a921a94285716591a48254a452615298428542a961425121a482546152425192764285617521a47694715485a682a642a642a57465a265))).map Grid.toRows)
private def box36647_9_gram711_run0 : Option (Grid 11) := box36647_9_gram711_run0Rows.map Grid.ofRows
private theorem box36647_9_gram711_run0_eq : (box36647_9_gram710_left.bind (run row36647Orientation.signs 8 0x319663a593756354915495736143438293729562a34292a16391a9619361534142313120321021a963a85397927672a532a491a431a48254438293729562a4526152a34292a1a7917691a961936142513120321021a963a8428532a491a431a46184825471544382a4528542a342a96142513240312081a921a99276428591a476946184825443824372a45298428542a9617451425181a921a94285716591a48254a452615298428542a961425121a482546152425192764285617521a47694715485a682a642a642a57465a265)) = box36647_9_gram711_run0 := by decide +kernel

private def box36647_9_gram711_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram711_run0.bind (run row36647Orientation.signs 8 0x319663a593756354915495736143438293729562a34292a16391a9619361534142313120321021a963a85397927672a532a491a431a48254438293729562a4526152a34292a1a7917691a961936142513120321021a963a8428532a491a431a46184825471544382a4528542a342a96142513240312081a921a99276428591a476946184825443824372a45298428542a9617451425181a921a94285716591a48254a452615298428542a961425121a482546152425192764285617521a4))).map Grid.toRows)
private def box36647_9_gram711_run8 : Option (Grid 11) := box36647_9_gram711_run8Rows.map Grid.ofRows
private theorem box36647_9_gram711_run8_eq : (box36647_9_gram711_run0.bind (run row36647Orientation.signs 8 0x319663a593756354915495736143438293729562a34292a16391a9619361534142313120321021a963a85397927672a532a491a431a48254438293729562a4526152a34292a1a7917691a961936142513120321021a963a8428532a491a431a46184825471544382a4528542a342a96142513240312081a921a99276428591a476946184825443824372a45298428542a9617451425181a921a94285716591a48254a452615298428542a961425121a482546152425192764285617521a4)) = box36647_9_gram711_run8 := by decide +kernel

private def box36647_9_gram711_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram711_run8.bind (run row36647Orientation.signs 8 0x319663a593756354915495736143438293729562a34292a16391a9619361534142313120321021a963a85397927672a532a491a431a48254438293729562a4526152a34292a1a7917691a961936142513120321021a963a8428532a491a431a46184825471544382a4528542a342a96142513240312081a921a99276428591a476946184825443824372a45298428542a9617451425181a921a94285716591a48254a452615298428542a9614251))).map Grid.toRows)
private def box36647_9_gram711_run16 : Option (Grid 11) := box36647_9_gram711_run16Rows.map Grid.ofRows
private theorem box36647_9_gram711_run16_eq : (box36647_9_gram711_run8.bind (run row36647Orientation.signs 8 0x319663a593756354915495736143438293729562a34292a16391a9619361534142313120321021a963a85397927672a532a491a431a48254438293729562a4526152a34292a1a7917691a961936142513120321021a963a8428532a491a431a46184825471544382a4528542a342a96142513240312081a921a99276428591a476946184825443824372a45298428542a9617451425181a921a94285716591a48254a452615298428542a9614251)) = box36647_9_gram711_run16 := by decide +kernel

private def box36647_9_gram711_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram711_run16.bind (run row36647Orientation.signs 8 0x319663a593756354915495736143438293729562a34292a16391a9619361534142313120321021a963a85397927672a532a491a431a48254438293729562a4526152a34292a1a7917691a961936142513120321021a963a8428532a491a431a46184825471544382a4528542a342a96142513240312081a921a99276428591a476946184825443824372a45298428542a9617451425181a921a942857165))).map Grid.toRows)
private def box36647_9_gram711_run24 : Option (Grid 11) := box36647_9_gram711_run24Rows.map Grid.ofRows
private theorem box36647_9_gram711_run24_eq : (box36647_9_gram711_run16.bind (run row36647Orientation.signs 8 0x319663a593756354915495736143438293729562a34292a16391a9619361534142313120321021a963a85397927672a532a491a431a48254438293729562a4526152a34292a1a7917691a961936142513120321021a963a8428532a491a431a46184825471544382a4528542a342a96142513240312081a921a99276428591a476946184825443824372a45298428542a9617451425181a921a942857165)) = box36647_9_gram711_run24 := by decide +kernel

private def box36647_9_gram711_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram711_run24.bind (run row36647Orientation.signs 8 0x319663a593756354915495736143438293729562a34292a16391a9619361534142313120321021a963a85397927672a532a491a431a48254438293729562a4526152a34292a1a7917691a961936142513120321021a963a8428532a491a431a46184825471544382a4528542a342a96142513240312081a921a99276428591a476946184825443824372a4529842))).map Grid.toRows)
private def box36647_9_gram711_run32 : Option (Grid 11) := box36647_9_gram711_run32Rows.map Grid.ofRows
private theorem box36647_9_gram711_run32_eq : (box36647_9_gram711_run24.bind (run row36647Orientation.signs 8 0x319663a593756354915495736143438293729562a34292a16391a9619361534142313120321021a963a85397927672a532a491a431a48254438293729562a4526152a34292a1a7917691a961936142513120321021a963a8428532a491a431a46184825471544382a4528542a342a96142513240312081a921a99276428591a476946184825443824372a4529842)) = box36647_9_gram711_run32 := by decide +kernel

private def box36647_9_gram711_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram711_run32.bind (run row36647Orientation.signs 8 0x319663a593756354915495736143438293729562a34292a16391a9619361534142313120321021a963a85397927672a532a491a431a48254438293729562a4526152a34292a1a7917691a961936142513120321021a963a8428532a491a431a46184825471544382a4528542a342a96142513240312081a921a992764285))).map Grid.toRows)
private def box36647_9_gram711_run40 : Option (Grid 11) := box36647_9_gram711_run40Rows.map Grid.ofRows
private theorem box36647_9_gram711_run40_eq : (box36647_9_gram711_run32.bind (run row36647Orientation.signs 8 0x319663a593756354915495736143438293729562a34292a16391a9619361534142313120321021a963a85397927672a532a491a431a48254438293729562a4526152a34292a1a7917691a961936142513120321021a963a8428532a491a431a46184825471544382a4528542a342a96142513240312081a921a992764285)) = box36647_9_gram711_run40 := by decide +kernel

private def box36647_9_gram711_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram711_run40.bind (run row36647Orientation.signs 8 0x319663a593756354915495736143438293729562a34292a16391a9619361534142313120321021a963a85397927672a532a491a431a48254438293729562a4526152a34292a1a7917691a961936142513120321021a963a8428532a491a431a46184825471544382a4528542a342))).map Grid.toRows)
private def box36647_9_gram711_run48 : Option (Grid 11) := box36647_9_gram711_run48Rows.map Grid.ofRows
private theorem box36647_9_gram711_run48_eq : (box36647_9_gram711_run40.bind (run row36647Orientation.signs 8 0x319663a593756354915495736143438293729562a34292a16391a9619361534142313120321021a963a85397927672a532a491a431a48254438293729562a4526152a34292a1a7917691a961936142513120321021a963a8428532a491a431a46184825471544382a4528542a342)) = box36647_9_gram711_run48 := by decide +kernel

private def box36647_9_gram711_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram711_run48.bind (run row36647Orientation.signs 8 0x319663a593756354915495736143438293729562a34292a16391a9619361534142313120321021a963a85397927672a532a491a431a48254438293729562a4526152a34292a1a7917691a961936142513120321021a963a8428532a491a4))).map Grid.toRows)
private def box36647_9_gram711_run56 : Option (Grid 11) := box36647_9_gram711_run56Rows.map Grid.ofRows
private theorem box36647_9_gram711_run56_eq : (box36647_9_gram711_run48.bind (run row36647Orientation.signs 8 0x319663a593756354915495736143438293729562a34292a16391a9619361534142313120321021a963a85397927672a532a491a431a48254438293729562a4526152a34292a1a7917691a961936142513120321021a963a8428532a491a4)) = box36647_9_gram711_run56 := by decide +kernel

private def box36647_9_gram711_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram711_run56.bind (run row36647Orientation.signs 8 0x319663a593756354915495736143438293729562a34292a16391a9619361534142313120321021a963a85397927672a532a491a431a48254438293729562a4526152a34292a1a7917691a9619361))).map Grid.toRows)
private def box36647_9_gram711_run64 : Option (Grid 11) := box36647_9_gram711_run64Rows.map Grid.ofRows
private theorem box36647_9_gram711_run64_eq : (box36647_9_gram711_run56.bind (run row36647Orientation.signs 8 0x319663a593756354915495736143438293729562a34292a16391a9619361534142313120321021a963a85397927672a532a491a431a48254438293729562a4526152a34292a1a7917691a9619361)) = box36647_9_gram711_run64 := by decide +kernel

private def box36647_9_gram711_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram711_run64.bind (run row36647Orientation.signs 8 0x319663a593756354915495736143438293729562a34292a16391a9619361534142313120321021a963a85397927672a532a491a431a48254438293729562))).map Grid.toRows)
private def box36647_9_gram711_run72 : Option (Grid 11) := box36647_9_gram711_run72Rows.map Grid.ofRows
private theorem box36647_9_gram711_run72_eq : (box36647_9_gram711_run64.bind (run row36647Orientation.signs 8 0x319663a593756354915495736143438293729562a34292a16391a9619361534142313120321021a963a85397927672a532a491a431a48254438293729562)) = box36647_9_gram711_run72 := by decide +kernel

private def box36647_9_gram711_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram711_run72.bind (run row36647Orientation.signs 8 0x319663a593756354915495736143438293729562a34292a16391a9619361534142313120321021a963a853979276))).map Grid.toRows)
private def box36647_9_gram711_run80 : Option (Grid 11) := box36647_9_gram711_run80Rows.map Grid.ofRows
private theorem box36647_9_gram711_run80_eq : (box36647_9_gram711_run72.bind (run row36647Orientation.signs 8 0x319663a593756354915495736143438293729562a34292a16391a9619361534142313120321021a963a853979276)) = box36647_9_gram711_run80 := by decide +kernel

private def box36647_9_gram711_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram711_run80.bind (run row36647Orientation.signs 8 0x319663a593756354915495736143438293729562a34292a16391a9619361))).map Grid.toRows)
private def box36647_9_gram711_run88 : Option (Grid 11) := box36647_9_gram711_run88Rows.map Grid.ofRows
private theorem box36647_9_gram711_run88_eq : (box36647_9_gram711_run80.bind (run row36647Orientation.signs 8 0x319663a593756354915495736143438293729562a34292a16391a9619361)) = box36647_9_gram711_run88 := by decide +kernel

private def box36647_9_gram711_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram711_run88.bind (run row36647Orientation.signs 7 0x319663a593756354915495736143))).map Grid.toRows)
private def box36647_9_gram711_run96 : Option (Grid 11) := box36647_9_gram711_run96Rows.map Grid.ofRows
private theorem box36647_9_gram711_run96_eq : (box36647_9_gram711_run88.bind (run row36647Orientation.signs 7 0x319663a593756354915495736143)) = box36647_9_gram711_run96 := by decide +kernel

private theorem box36647_9_gram711_run : box36647_9_gram710_left.bind (run row36647Orientation.signs 103 0x319663a593756354915495736143438293729562a34292a16391a9619361534142313120321021a963a85397927672a532a491a431a48254438293729562a4526152a34292a1a7917691a961936142513120321021a963a8428532a491a431a46184825471544382a4528542a342a96142513240312081a921a99276428591a476946184825443824372a45298428542a9617451425181a921a94285716591a48254a452615298428542a961425121a482546152425192764285617521a47694715485a682a642a642a57465a265) = box36647_9_gram711_run96 :=
  run_from_eq row36647Orientation.signs 8 95 0x319663a593756354915495736143438293729562a34292a16391a9619361534142313120321021a963a85397927672a532a491a431a48254438293729562a4526152a34292a1a7917691a961936142513120321021a963a8428532a491a431a46184825471544382a4528542a342a96142513240312081a921a99276428591a476946184825443824372a45298428542a9617451425181a921a94285716591a48254a452615298428542a961425121a482546152425192764285617521a47694715485a682a642a642a57465a265 box36647_9_gram711_run0_eq (run_from_eq row36647Orientation.signs 8 87 0x319663a593756354915495736143438293729562a34292a16391a9619361534142313120321021a963a85397927672a532a491a431a48254438293729562a4526152a34292a1a7917691a961936142513120321021a963a8428532a491a431a46184825471544382a4528542a342a96142513240312081a921a99276428591a476946184825443824372a45298428542a9617451425181a921a94285716591a48254a452615298428542a961425121a482546152425192764285617521a4 box36647_9_gram711_run8_eq (run_from_eq row36647Orientation.signs 8 79 0x319663a593756354915495736143438293729562a34292a16391a9619361534142313120321021a963a85397927672a532a491a431a48254438293729562a4526152a34292a1a7917691a961936142513120321021a963a8428532a491a431a46184825471544382a4528542a342a96142513240312081a921a99276428591a476946184825443824372a45298428542a9617451425181a921a94285716591a48254a452615298428542a9614251 box36647_9_gram711_run16_eq (run_from_eq row36647Orientation.signs 8 71 0x319663a593756354915495736143438293729562a34292a16391a9619361534142313120321021a963a85397927672a532a491a431a48254438293729562a4526152a34292a1a7917691a961936142513120321021a963a8428532a491a431a46184825471544382a4528542a342a96142513240312081a921a99276428591a476946184825443824372a45298428542a9617451425181a921a942857165 box36647_9_gram711_run24_eq (run_from_eq row36647Orientation.signs 8 63 0x319663a593756354915495736143438293729562a34292a16391a9619361534142313120321021a963a85397927672a532a491a431a48254438293729562a4526152a34292a1a7917691a961936142513120321021a963a8428532a491a431a46184825471544382a4528542a342a96142513240312081a921a99276428591a476946184825443824372a4529842 box36647_9_gram711_run32_eq (run_from_eq row36647Orientation.signs 8 55 0x319663a593756354915495736143438293729562a34292a16391a9619361534142313120321021a963a85397927672a532a491a431a48254438293729562a4526152a34292a1a7917691a961936142513120321021a963a8428532a491a431a46184825471544382a4528542a342a96142513240312081a921a992764285 box36647_9_gram711_run40_eq (run_from_eq row36647Orientation.signs 8 47 0x319663a593756354915495736143438293729562a34292a16391a9619361534142313120321021a963a85397927672a532a491a431a48254438293729562a4526152a34292a1a7917691a961936142513120321021a963a8428532a491a431a46184825471544382a4528542a342 box36647_9_gram711_run48_eq (run_from_eq row36647Orientation.signs 8 39 0x319663a593756354915495736143438293729562a34292a16391a9619361534142313120321021a963a85397927672a532a491a431a48254438293729562a4526152a34292a1a7917691a961936142513120321021a963a8428532a491a4 box36647_9_gram711_run56_eq (run_from_eq row36647Orientation.signs 8 31 0x319663a593756354915495736143438293729562a34292a16391a9619361534142313120321021a963a85397927672a532a491a431a48254438293729562a4526152a34292a1a7917691a9619361 box36647_9_gram711_run64_eq (run_from_eq row36647Orientation.signs 8 23 0x319663a593756354915495736143438293729562a34292a16391a9619361534142313120321021a963a85397927672a532a491a431a48254438293729562 box36647_9_gram711_run72_eq (run_from_eq row36647Orientation.signs 8 15 0x319663a593756354915495736143438293729562a34292a16391a9619361534142313120321021a963a853979276 box36647_9_gram711_run80_eq (run_from_eq row36647Orientation.signs 8 7 0x319663a593756354915495736143438293729562a34292a16391a9619361 box36647_9_gram711_run88_eq (box36647_9_gram711_run96_eq))))))))))))

def box36647_9_gram711 : Tree 11 := .close 103 0x319663a593756354915495736143438293729562a34292a16391a9619361534142313120321021a963a85397927672a532a491a431a48254438293729562a4526152a34292a1a7917691a961936142513120321021a963a8428532a491a431a46184825471544382a4528542a342a96142513240312081a921a99276428591a476946184825443824372a45298428542a9617451425181a921a94285716591a48254a452615298428542a961425121a482546152425192764285617521a47694715485a682a642a642a57465a265
private theorem box36647_9_gram711_checked : box36647_9_gram711.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram710_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram711_run (by decide +kernel)

private def box36647_9_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram710_right.bind (run row36647Orientation.signs 3 0x65a885a68654))).map Grid.toRows)
private def box36647_9_gram712_run0 : Option (Grid 11) := box36647_9_gram712_run0Rows.map Grid.ofRows
private theorem box36647_9_gram712_run0_eq : (box36647_9_gram710_right.bind (run row36647Orientation.signs 3 0x65a885a68654)) = box36647_9_gram712_run0 := by decide +kernel

private theorem box36647_9_gram712_run : box36647_9_gram710_right.bind (run row36647Orientation.signs 3 0x65a885a68654) = box36647_9_gram712_run0 :=
  box36647_9_gram712_run0_eq

def box36647_9_gram712 : Tree 11 := .close 3 0x65a885a68654
private theorem box36647_9_gram712_checked : box36647_9_gram712.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram710_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram712_run (by decide +kernel)

def box36647_9_gram710 : Tree 11 := .split 2 0x91549564 5 6 (123071375937892) box36647_9_gram711 box36647_9_gram712
private theorem box36647_9_gram710_checked : box36647_9_gram710.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram709_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram710_run box36647_9_gram710_left_eq box36647_9_gram710_right_eq box36647_9_gram711_checked box36647_9_gram712_checked

private def box36647_9_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram709_right.bind (run row36647Orientation.signs 1 0x6054))).map Grid.toRows)
private def box36647_9_gram713_run0 : Option (Grid 11) := box36647_9_gram713_run0Rows.map Grid.ofRows
private theorem box36647_9_gram713_run0_eq : (box36647_9_gram709_right.bind (run row36647Orientation.signs 1 0x6054)) = box36647_9_gram713_run0 := by decide +kernel

private theorem box36647_9_gram713_run : box36647_9_gram709_right.bind (run row36647Orientation.signs 1 0x6054) = box36647_9_gram713_run0 :=
  box36647_9_gram713_run0_eq

def box36647_9_gram713 : Tree 11 := .close 1 0x6054
private theorem box36647_9_gram713_checked : box36647_9_gram713.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram709_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram713_run (by decide +kernel)

def box36647_9_gram709 : Tree 11 := .split 4 0xa964a49698648654 4 5 (173368048372834) box36647_9_gram710 box36647_9_gram713
private theorem box36647_9_gram709_checked : box36647_9_gram709.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram708_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram709_run box36647_9_gram709_left_eq box36647_9_gram709_right_eq box36647_9_gram710_checked box36647_9_gram713_checked

private def box36647_9_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram708_right.bind (run row36647Orientation.signs 2 0xa9649864))).map Grid.toRows)
private def box36647_9_gram714_run0 : Option (Grid 11) := box36647_9_gram714_run0Rows.map Grid.ofRows
private theorem box36647_9_gram714_run0_eq : (box36647_9_gram708_right.bind (run row36647Orientation.signs 2 0xa9649864)) = box36647_9_gram714_run0 := by decide +kernel

private theorem box36647_9_gram714_run : box36647_9_gram708_right.bind (run row36647Orientation.signs 2 0xa9649864) = box36647_9_gram714_run0 :=
  box36647_9_gram714_run0_eq

private def box36647_9_gram714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram714_run0 0 0 4 5 (173368048372834) false).map Grid.toRows)
private def box36647_9_gram714_left : Option (Grid 11) := box36647_9_gram714_leftRows.map Grid.ofRows
private theorem box36647_9_gram714_left_eq : splitChild? row36647Orientation.signs box36647_9_gram714_run0 0 0 4 5 (173368048372834) false = box36647_9_gram714_left := by decide +kernel

private def box36647_9_gram714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram714_run0 0 0 4 5 (173368048372834) true).map Grid.toRows)
private def box36647_9_gram714_right : Option (Grid 11) := box36647_9_gram714_rightRows.map Grid.ofRows
private theorem box36647_9_gram714_right_eq : splitChild? row36647Orientation.signs box36647_9_gram714_run0 0 0 4 5 (173368048372834) true = box36647_9_gram714_right := by decide +kernel

private def box36647_9_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram714_left.bind (run row36647Orientation.signs 8 0x425181a921a94296825492a1a96142516194615221a9927676a591a4a791a96191a4619471546152a96121a991a461946152a961745121a991a461949154))).map Grid.toRows)
private def box36647_9_gram715_run0 : Option (Grid 11) := box36647_9_gram715_run0Rows.map Grid.ofRows
private theorem box36647_9_gram715_run0_eq : (box36647_9_gram714_left.bind (run row36647Orientation.signs 8 0x425181a921a94296825492a1a96142516194615221a9927676a591a4a791a96191a4619471546152a96121a991a461946152a961745121a991a461949154)) = box36647_9_gram715_run0 := by decide +kernel

private def box36647_9_gram715_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram715_run0.bind (run row36647Orientation.signs 8 0x425181a921a94296825492a1a96142516194615221a9927676a591a4a791a96191a4619471546152a96121a991a4))).map Grid.toRows)
private def box36647_9_gram715_run8 : Option (Grid 11) := box36647_9_gram715_run8Rows.map Grid.ofRows
private theorem box36647_9_gram715_run8_eq : (box36647_9_gram715_run0.bind (run row36647Orientation.signs 8 0x425181a921a94296825492a1a96142516194615221a9927676a591a4a791a96191a4619471546152a96121a991a4)) = box36647_9_gram715_run8 := by decide +kernel

private def box36647_9_gram715_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram715_run8.bind (run row36647Orientation.signs 8 0x425181a921a94296825492a1a96142516194615221a9927676a591a4a791))).map Grid.toRows)
private def box36647_9_gram715_run16 : Option (Grid 11) := box36647_9_gram715_run16Rows.map Grid.ofRows
private theorem box36647_9_gram715_run16_eq : (box36647_9_gram715_run8.bind (run row36647Orientation.signs 8 0x425181a921a94296825492a1a96142516194615221a9927676a591a4a791)) = box36647_9_gram715_run16 := by decide +kernel

private def box36647_9_gram715_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram715_run16.bind (run row36647Orientation.signs 7 0x425181a921a94296825492a1a961))).map Grid.toRows)
private def box36647_9_gram715_run24 : Option (Grid 11) := box36647_9_gram715_run24Rows.map Grid.ofRows
private theorem box36647_9_gram715_run24_eq : (box36647_9_gram715_run16.bind (run row36647Orientation.signs 7 0x425181a921a94296825492a1a961)) = box36647_9_gram715_run24 := by decide +kernel

private theorem box36647_9_gram715_run : box36647_9_gram714_left.bind (run row36647Orientation.signs 31 0x425181a921a94296825492a1a96142516194615221a9927676a591a4a791a96191a4619471546152a96121a991a461946152a961745121a991a461949154) = box36647_9_gram715_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x425181a921a94296825492a1a96142516194615221a9927676a591a4a791a96191a4619471546152a96121a991a461946152a961745121a991a461949154 box36647_9_gram715_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x425181a921a94296825492a1a96142516194615221a9927676a591a4a791a96191a4619471546152a96121a991a4 box36647_9_gram715_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x425181a921a94296825492a1a96142516194615221a9927676a591a4a791 box36647_9_gram715_run16_eq (box36647_9_gram715_run24_eq)))

private def box36647_9_gram715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram715_run24 0 0 4 6 (-123071375937893) false).map Grid.toRows)
private def box36647_9_gram715_left : Option (Grid 11) := box36647_9_gram715_leftRows.map Grid.ofRows
private theorem box36647_9_gram715_left_eq : splitChild? row36647Orientation.signs box36647_9_gram715_run24 0 0 4 6 (-123071375937893) false = box36647_9_gram715_left := by decide +kernel

private def box36647_9_gram715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram715_run24 0 0 4 6 (-123071375937893) true).map Grid.toRows)
private def box36647_9_gram715_right : Option (Grid 11) := box36647_9_gram715_rightRows.map Grid.ofRows
private theorem box36647_9_gram715_right_eq : splitChild? row36647Orientation.signs box36647_9_gram715_run24 0 0 4 6 (-123071375937893) true = box36647_9_gram715_right := by decide +kernel

private def box36647_9_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram715_left.bind (run row36647Orientation.signs 8 0x937293a13120321072a532a431a4a794a2644382437274627691a391a291a961a46142518241321021a982a64296927692a491a461a4a294a264816461527691a961a46142518641312081a921a942969276618491648652615292a17691a961854181a921a982a661a46184986491648654))).map Grid.toRows)
private def box36647_9_gram716_run0 : Option (Grid 11) := box36647_9_gram716_run0Rows.map Grid.ofRows
private theorem box36647_9_gram716_run0_eq : (box36647_9_gram715_left.bind (run row36647Orientation.signs 8 0x937293a13120321072a532a431a4a794a2644382437274627691a391a291a961a46142518241321021a982a64296927692a491a461a4a294a264816461527691a961a46142518641312081a921a942969276618491648652615292a17691a961854181a921a982a661a46184986491648654)) = box36647_9_gram716_run0 := by decide +kernel

private def box36647_9_gram716_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram716_run0.bind (run row36647Orientation.signs 8 0x937293a13120321072a532a431a4a794a2644382437274627691a391a291a961a46142518241321021a982a64296927692a491a461a4a294a264816461527691a961a46142518641312081a921a942969276618491648652615292a17691a9618541))).map Grid.toRows)
private def box36647_9_gram716_run8 : Option (Grid 11) := box36647_9_gram716_run8Rows.map Grid.ofRows
private theorem box36647_9_gram716_run8_eq : (box36647_9_gram716_run0.bind (run row36647Orientation.signs 8 0x937293a13120321072a532a431a4a794a2644382437274627691a391a291a961a46142518241321021a982a64296927692a491a461a4a294a264816461527691a961a46142518641312081a921a942969276618491648652615292a17691a9618541)) = box36647_9_gram716_run8 := by decide +kernel

private def box36647_9_gram716_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram716_run8.bind (run row36647Orientation.signs 8 0x937293a13120321072a532a431a4a794a2644382437274627691a391a291a961a46142518241321021a982a64296927692a491a461a4a294a264816461527691a961a46142518641312081a921a942969276))).map Grid.toRows)
private def box36647_9_gram716_run16 : Option (Grid 11) := box36647_9_gram716_run16Rows.map Grid.ofRows
private theorem box36647_9_gram716_run16_eq : (box36647_9_gram716_run8.bind (run row36647Orientation.signs 8 0x937293a13120321072a532a431a4a794a2644382437274627691a391a291a961a46142518241321021a982a64296927692a491a461a4a294a264816461527691a961a46142518641312081a921a942969276)) = box36647_9_gram716_run16 := by decide +kernel

private def box36647_9_gram716_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram716_run16.bind (run row36647Orientation.signs 8 0x937293a13120321072a532a431a4a794a2644382437274627691a391a291a961a46142518241321021a982a64296927692a491a461a4a294a264816461527691a961))).map Grid.toRows)
private def box36647_9_gram716_run24 : Option (Grid 11) := box36647_9_gram716_run24Rows.map Grid.ofRows
private theorem box36647_9_gram716_run24_eq : (box36647_9_gram716_run16.bind (run row36647Orientation.signs 8 0x937293a13120321072a532a431a4a794a2644382437274627691a391a291a961a46142518241321021a982a64296927692a491a461a4a294a264816461527691a961)) = box36647_9_gram716_run24 := by decide +kernel

private def box36647_9_gram716_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram716_run24.bind (run row36647Orientation.signs 8 0x937293a13120321072a532a431a4a794a2644382437274627691a391a291a961a46142518241321021a982a64296927692a4))).map Grid.toRows)
private def box36647_9_gram716_run32 : Option (Grid 11) := box36647_9_gram716_run32Rows.map Grid.ofRows
private theorem box36647_9_gram716_run32_eq : (box36647_9_gram716_run24.bind (run row36647Orientation.signs 8 0x937293a13120321072a532a431a4a794a2644382437274627691a391a291a961a46142518241321021a982a64296927692a4)) = box36647_9_gram716_run32 := by decide +kernel

private def box36647_9_gram716_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram716_run32.bind (run row36647Orientation.signs 8 0x937293a13120321072a532a431a4a794a2644382437274627691a391a291a961a461))).map Grid.toRows)
private def box36647_9_gram716_run40 : Option (Grid 11) := box36647_9_gram716_run40Rows.map Grid.ofRows
private theorem box36647_9_gram716_run40_eq : (box36647_9_gram716_run32.bind (run row36647Orientation.signs 8 0x937293a13120321072a532a431a4a794a2644382437274627691a391a291a961a461)) = box36647_9_gram716_run40 := by decide +kernel

private def box36647_9_gram716_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram716_run40.bind (run row36647Orientation.signs 8 0x937293a13120321072a532a431a4a794a264))).map Grid.toRows)
private def box36647_9_gram716_run48 : Option (Grid 11) := box36647_9_gram716_run48Rows.map Grid.ofRows
private theorem box36647_9_gram716_run48_eq : (box36647_9_gram716_run40.bind (run row36647Orientation.signs 8 0x937293a13120321072a532a431a4a794a264)) = box36647_9_gram716_run48 := by decide +kernel

private def box36647_9_gram716_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram716_run48.bind (run row36647Orientation.signs 1 0x9372))).map Grid.toRows)
private def box36647_9_gram716_run56 : Option (Grid 11) := box36647_9_gram716_run56Rows.map Grid.ofRows
private theorem box36647_9_gram716_run56_eq : (box36647_9_gram716_run48.bind (run row36647Orientation.signs 1 0x9372)) = box36647_9_gram716_run56 := by decide +kernel

private theorem box36647_9_gram716_run : box36647_9_gram715_left.bind (run row36647Orientation.signs 57 0x937293a13120321072a532a431a4a794a2644382437274627691a391a291a961a46142518241321021a982a64296927692a491a461a4a294a264816461527691a961a46142518641312081a921a942969276618491648652615292a17691a961854181a921a982a661a46184986491648654) = box36647_9_gram716_run56 :=
  run_from_eq row36647Orientation.signs 8 49 0x937293a13120321072a532a431a4a794a2644382437274627691a391a291a961a46142518241321021a982a64296927692a491a461a4a294a264816461527691a961a46142518641312081a921a942969276618491648652615292a17691a961854181a921a982a661a46184986491648654 box36647_9_gram716_run0_eq (run_from_eq row36647Orientation.signs 8 41 0x937293a13120321072a532a431a4a794a2644382437274627691a391a291a961a46142518241321021a982a64296927692a491a461a4a294a264816461527691a961a46142518641312081a921a942969276618491648652615292a17691a9618541 box36647_9_gram716_run8_eq (run_from_eq row36647Orientation.signs 8 33 0x937293a13120321072a532a431a4a794a2644382437274627691a391a291a961a46142518241321021a982a64296927692a491a461a4a294a264816461527691a961a46142518641312081a921a942969276 box36647_9_gram716_run16_eq (run_from_eq row36647Orientation.signs 8 25 0x937293a13120321072a532a431a4a794a2644382437274627691a391a291a961a46142518241321021a982a64296927692a491a461a4a294a264816461527691a961 box36647_9_gram716_run24_eq (run_from_eq row36647Orientation.signs 8 17 0x937293a13120321072a532a431a4a794a2644382437274627691a391a291a961a46142518241321021a982a64296927692a4 box36647_9_gram716_run32_eq (run_from_eq row36647Orientation.signs 8 9 0x937293a13120321072a532a431a4a794a2644382437274627691a391a291a961a461 box36647_9_gram716_run40_eq (run_from_eq row36647Orientation.signs 8 1 0x937293a13120321072a532a431a4a794a264 box36647_9_gram716_run48_eq (box36647_9_gram716_run56_eq)))))))

def box36647_9_gram716 : Tree 11 := .close 57 0x937293a13120321072a532a431a4a794a2644382437274627691a391a291a961a46142518241321021a982a64296927692a491a461a4a294a264816461527691a961a46142518641312081a921a942969276618491648652615292a17691a961854181a921a982a661a46184986491648654
private theorem box36647_9_gram716_checked : box36647_9_gram716.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram715_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram716_run (by decide +kernel)

private def box36647_9_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram715_right.bind (run row36647Orientation.signs 8 0xa241a42121a9429692a4a2649164a462))).map Grid.toRows)
private def box36647_9_gram717_run0 : Option (Grid 11) := box36647_9_gram717_run0Rows.map Grid.ofRows
private theorem box36647_9_gram717_run0_eq : (box36647_9_gram715_right.bind (run row36647Orientation.signs 8 0xa241a42121a9429692a4a2649164a462)) = box36647_9_gram717_run0 := by decide +kernel

private theorem box36647_9_gram717_run : box36647_9_gram715_right.bind (run row36647Orientation.signs 8 0xa241a42121a9429692a4a2649164a462) = box36647_9_gram717_run0 :=
  box36647_9_gram717_run0_eq

def box36647_9_gram717 : Tree 11 := .close 8 0xa241a42121a9429692a4a2649164a462
private theorem box36647_9_gram717_checked : box36647_9_gram717.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram715_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram717_run (by decide +kernel)

def box36647_9_gram715 : Tree 11 := .split 31 0x425181a921a94296825492a1a96142516194615221a9927676a591a4a791a96191a4619471546152a96121a991a461946152a961745121a991a461949154 4 6 (-123071375937893) box36647_9_gram716 box36647_9_gram717
private theorem box36647_9_gram715_checked : box36647_9_gram715.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram714_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram715_run box36647_9_gram715_left_eq box36647_9_gram715_right_eq box36647_9_gram716_checked box36647_9_gram717_checked

private def box36647_9_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram714_right.bind (run row36647Orientation.signs 8 0xa297a276927676a592a572a5a785a265a24343828732a79176916591a9619561a461425195418541321021a9319782a672a5719591a461a481648254615293a1a791a291a9619561a461425186419541312021a981a6927691a461a461527691a961a46121a9927691a461a4619461527691a96121a9927691a476946194a9648654915481547154a45174519541))).map Grid.toRows)
private def box36647_9_gram718_run0 : Option (Grid 11) := box36647_9_gram718_run0Rows.map Grid.ofRows
private theorem box36647_9_gram718_run0_eq : (box36647_9_gram714_right.bind (run row36647Orientation.signs 8 0xa297a276927676a592a572a5a785a265a24343828732a79176916591a9619561a461425195418541321021a9319782a672a5719591a461a481648254615293a1a791a291a9619561a461425186419541312021a981a6927691a461a461527691a961a46121a9927691a461a4619461527691a96121a9927691a476946194a9648654915481547154a45174519541)) = box36647_9_gram718_run0 := by decide +kernel

private def box36647_9_gram718_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram718_run0.bind (run row36647Orientation.signs 8 0xa297a276927676a592a572a5a785a265a24343828732a79176916591a9619561a461425195418541321021a9319782a672a5719591a461a481648254615293a1a791a291a9619561a461425186419541312021a981a6927691a461a461527691a961a46121a9927691a461a4619461527691a96121a9927691a476946194))).map Grid.toRows)
private def box36647_9_gram718_run8 : Option (Grid 11) := box36647_9_gram718_run8Rows.map Grid.ofRows
private theorem box36647_9_gram718_run8_eq : (box36647_9_gram718_run0.bind (run row36647Orientation.signs 8 0xa297a276927676a592a572a5a785a265a24343828732a79176916591a9619561a461425195418541321021a9319782a672a5719591a461a481648254615293a1a791a291a9619561a461425186419541312021a981a6927691a461a461527691a961a46121a9927691a461a4619461527691a96121a9927691a476946194)) = box36647_9_gram718_run8 := by decide +kernel

private def box36647_9_gram718_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram718_run8.bind (run row36647Orientation.signs 8 0xa297a276927676a592a572a5a785a265a24343828732a79176916591a9619561a461425195418541321021a9319782a672a5719591a461a481648254615293a1a791a291a9619561a461425186419541312021a981a6927691a461a461527691a961a46121a9927691a461a46194))).map Grid.toRows)
private def box36647_9_gram718_run16 : Option (Grid 11) := box36647_9_gram718_run16Rows.map Grid.ofRows
private theorem box36647_9_gram718_run16_eq : (box36647_9_gram718_run8.bind (run row36647Orientation.signs 8 0xa297a276927676a592a572a5a785a265a24343828732a79176916591a9619561a461425195418541321021a9319782a672a5719591a461a481648254615293a1a791a291a9619561a461425186419541312021a981a6927691a461a461527691a961a46121a9927691a461a46194)) = box36647_9_gram718_run16 := by decide +kernel

private def box36647_9_gram718_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram718_run16.bind (run row36647Orientation.signs 8 0xa297a276927676a592a572a5a785a265a24343828732a79176916591a9619561a461425195418541321021a9319782a672a5719591a461a481648254615293a1a791a291a9619561a461425186419541312021a981a6927691a461a46152))).map Grid.toRows)
private def box36647_9_gram718_run24 : Option (Grid 11) := box36647_9_gram718_run24Rows.map Grid.ofRows
private theorem box36647_9_gram718_run24_eq : (box36647_9_gram718_run16.bind (run row36647Orientation.signs 8 0xa297a276927676a592a572a5a785a265a24343828732a79176916591a9619561a461425195418541321021a9319782a672a5719591a461a481648254615293a1a791a291a9619561a461425186419541312021a981a6927691a461a46152)) = box36647_9_gram718_run24 := by decide +kernel

private def box36647_9_gram718_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram718_run24.bind (run row36647Orientation.signs 8 0xa297a276927676a592a572a5a785a265a24343828732a79176916591a9619561a461425195418541321021a9319782a672a5719591a461a481648254615293a1a791a291a9619561a46142518641))).map Grid.toRows)
private def box36647_9_gram718_run32 : Option (Grid 11) := box36647_9_gram718_run32Rows.map Grid.ofRows
private theorem box36647_9_gram718_run32_eq : (box36647_9_gram718_run24.bind (run row36647Orientation.signs 8 0xa297a276927676a592a572a5a785a265a24343828732a79176916591a9619561a461425195418541321021a9319782a672a5719591a461a481648254615293a1a791a291a9619561a46142518641)) = box36647_9_gram718_run32 := by decide +kernel

private def box36647_9_gram718_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram718_run32.bind (run row36647Orientation.signs 8 0xa297a276927676a592a572a5a785a265a24343828732a79176916591a9619561a461425195418541321021a9319782a672a5719591a461a4816482546152))).map Grid.toRows)
private def box36647_9_gram718_run40 : Option (Grid 11) := box36647_9_gram718_run40Rows.map Grid.ofRows
private theorem box36647_9_gram718_run40_eq : (box36647_9_gram718_run32.bind (run row36647Orientation.signs 8 0xa297a276927676a592a572a5a785a265a24343828732a79176916591a9619561a461425195418541321021a9319782a672a5719591a461a4816482546152)) = box36647_9_gram718_run40 := by decide +kernel

private def box36647_9_gram718_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram718_run40.bind (run row36647Orientation.signs 8 0xa297a276927676a592a572a5a785a265a24343828732a79176916591a9619561a461425195418541321021a93197))).map Grid.toRows)
private def box36647_9_gram718_run48 : Option (Grid 11) := box36647_9_gram718_run48Rows.map Grid.ofRows
private theorem box36647_9_gram718_run48_eq : (box36647_9_gram718_run40.bind (run row36647Orientation.signs 8 0xa297a276927676a592a572a5a785a265a24343828732a79176916591a9619561a461425195418541321021a93197)) = box36647_9_gram718_run48 := by decide +kernel

private def box36647_9_gram718_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram718_run48.bind (run row36647Orientation.signs 8 0xa297a276927676a592a572a5a785a265a24343828732a79176916591a961))).map Grid.toRows)
private def box36647_9_gram718_run56 : Option (Grid 11) := box36647_9_gram718_run56Rows.map Grid.ofRows
private theorem box36647_9_gram718_run56_eq : (box36647_9_gram718_run48.bind (run row36647Orientation.signs 8 0xa297a276927676a592a572a5a785a265a24343828732a79176916591a961)) = box36647_9_gram718_run56 := by decide +kernel

private def box36647_9_gram718_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram718_run56.bind (run row36647Orientation.signs 7 0xa297a276927676a592a572a5a785))).map Grid.toRows)
private def box36647_9_gram718_run64 : Option (Grid 11) := box36647_9_gram718_run64Rows.map Grid.ofRows
private theorem box36647_9_gram718_run64_eq : (box36647_9_gram718_run56.bind (run row36647Orientation.signs 7 0xa297a276927676a592a572a5a785)) = box36647_9_gram718_run64 := by decide +kernel

private theorem box36647_9_gram718_run : box36647_9_gram714_right.bind (run row36647Orientation.signs 71 0xa297a276927676a592a572a5a785a265a24343828732a79176916591a9619561a461425195418541321021a9319782a672a5719591a461a481648254615293a1a791a291a9619561a461425186419541312021a981a6927691a461a461527691a961a46121a9927691a461a4619461527691a96121a9927691a476946194a9648654915481547154a45174519541) = box36647_9_gram718_run64 :=
  run_from_eq row36647Orientation.signs 8 63 0xa297a276927676a592a572a5a785a265a24343828732a79176916591a9619561a461425195418541321021a9319782a672a5719591a461a481648254615293a1a791a291a9619561a461425186419541312021a981a6927691a461a461527691a961a46121a9927691a461a4619461527691a96121a9927691a476946194a9648654915481547154a45174519541 box36647_9_gram718_run0_eq (run_from_eq row36647Orientation.signs 8 55 0xa297a276927676a592a572a5a785a265a24343828732a79176916591a9619561a461425195418541321021a9319782a672a5719591a461a481648254615293a1a791a291a9619561a461425186419541312021a981a6927691a461a461527691a961a46121a9927691a461a4619461527691a96121a9927691a476946194 box36647_9_gram718_run8_eq (run_from_eq row36647Orientation.signs 8 47 0xa297a276927676a592a572a5a785a265a24343828732a79176916591a9619561a461425195418541321021a9319782a672a5719591a461a481648254615293a1a791a291a9619561a461425186419541312021a981a6927691a461a461527691a961a46121a9927691a461a46194 box36647_9_gram718_run16_eq (run_from_eq row36647Orientation.signs 8 39 0xa297a276927676a592a572a5a785a265a24343828732a79176916591a9619561a461425195418541321021a9319782a672a5719591a461a481648254615293a1a791a291a9619561a461425186419541312021a981a6927691a461a46152 box36647_9_gram718_run24_eq (run_from_eq row36647Orientation.signs 8 31 0xa297a276927676a592a572a5a785a265a24343828732a79176916591a9619561a461425195418541321021a9319782a672a5719591a461a481648254615293a1a791a291a9619561a46142518641 box36647_9_gram718_run32_eq (run_from_eq row36647Orientation.signs 8 23 0xa297a276927676a592a572a5a785a265a24343828732a79176916591a9619561a461425195418541321021a9319782a672a5719591a461a4816482546152 box36647_9_gram718_run40_eq (run_from_eq row36647Orientation.signs 8 15 0xa297a276927676a592a572a5a785a265a24343828732a79176916591a9619561a461425195418541321021a93197 box36647_9_gram718_run48_eq (run_from_eq row36647Orientation.signs 8 7 0xa297a276927676a592a572a5a785a265a24343828732a79176916591a961 box36647_9_gram718_run56_eq (box36647_9_gram718_run64_eq))))))))

def box36647_9_gram718 : Tree 11 := .close 71 0xa297a276927676a592a572a5a785a265a24343828732a79176916591a9619561a461425195418541321021a9319782a672a5719591a461a481648254615293a1a791a291a9619561a461425186419541312021a981a6927691a461a461527691a961a46121a9927691a461a4619461527691a96121a9927691a476946194a9648654915481547154a45174519541
private theorem box36647_9_gram718_checked : box36647_9_gram718.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram714_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram718_run (by decide +kernel)

def box36647_9_gram714 : Tree 11 := .split 2 0xa9649864 4 5 (173368048372834) box36647_9_gram715 box36647_9_gram718
private theorem box36647_9_gram714_checked : box36647_9_gram714.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram708_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram714_run box36647_9_gram714_left_eq box36647_9_gram714_right_eq box36647_9_gram715_checked box36647_9_gram718_checked

def box36647_9_gram708 : Tree 11 := .split 2 0xa2656152 4 6 (-148219712155364) box36647_9_gram709 box36647_9_gram714
private theorem box36647_9_gram708_checked : box36647_9_gram708.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram707_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram708_run box36647_9_gram708_left_eq box36647_9_gram708_right_eq box36647_9_gram709_checked box36647_9_gram714_checked

private def box36647_9_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram707_right.bind (run row36647Orientation.signs 8 0x9154715471a295a642a57465a2658654))).map Grid.toRows)
private def box36647_9_gram719_run0 : Option (Grid 11) := box36647_9_gram719_run0Rows.map Grid.ofRows
private theorem box36647_9_gram719_run0_eq : (box36647_9_gram707_right.bind (run row36647Orientation.signs 8 0x9154715471a295a642a57465a2658654)) = box36647_9_gram719_run0 := by decide +kernel

private theorem box36647_9_gram719_run : box36647_9_gram707_right.bind (run row36647Orientation.signs 8 0x9154715471a295a642a57465a2658654) = box36647_9_gram719_run0 :=
  box36647_9_gram719_run0_eq

private def box36647_9_gram719_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram719_run0 0 0 4 6 (-140955007861027) false).map Grid.toRows)
private def box36647_9_gram719_left : Option (Grid 11) := box36647_9_gram719_leftRows.map Grid.ofRows
private theorem box36647_9_gram719_left_eq : splitChild? row36647Orientation.signs box36647_9_gram719_run0 0 0 4 6 (-140955007861027) false = box36647_9_gram719_left := by decide +kernel

private def box36647_9_gram719_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram719_run0 0 0 4 6 (-140955007861027) true).map Grid.toRows)
private def box36647_9_gram719_right : Option (Grid 11) := box36647_9_gram719_rightRows.map Grid.ofRows
private theorem box36647_9_gram719_right_eq : splitChild? row36647Orientation.signs box36647_9_gram719_run0 0 0 4 6 (-140955007861027) true = box36647_9_gram719_right := by decide +kernel

private def box36647_9_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram719_left.bind (run row36647Orientation.signs 1 0x6054))).map Grid.toRows)
private def box36647_9_gram720_run0 : Option (Grid 11) := box36647_9_gram720_run0Rows.map Grid.ofRows
private theorem box36647_9_gram720_run0_eq : (box36647_9_gram719_left.bind (run row36647Orientation.signs 1 0x6054)) = box36647_9_gram720_run0 := by decide +kernel

private theorem box36647_9_gram720_run : box36647_9_gram719_left.bind (run row36647Orientation.signs 1 0x6054) = box36647_9_gram720_run0 :=
  box36647_9_gram720_run0_eq

def box36647_9_gram720 : Tree 11 := .close 1 0x6054
private theorem box36647_9_gram720_checked : box36647_9_gram720.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram719_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram720_run (by decide +kernel)

private def box36647_9_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram719_right.bind (run row36647Orientation.signs 8 0x21a963a8a296429686a56152a34292a1a9614251324021a9a296429682a591a485946184825443729562a452615292a1a961425181a921a9a296429691a46184a452615292a1a961425181a921a991a461849864a4526152a961425121a981a6429686a591a461a4859461729562a45292a1a961425121a9429691a461849864a452615292a1a961425121a981a6429686a591a4859498649562615292a1a96121a986a591a4859498649562615292a1a96191a421a46152a961425186a521a48594986461524251429686a521a485949864956292a1425121a9927686a5617591a476948594a96498649564))).map Grid.toRows)
private def box36647_9_gram721_run0 : Option (Grid 11) := box36647_9_gram721_run0Rows.map Grid.ofRows
private theorem box36647_9_gram721_run0_eq : (box36647_9_gram719_right.bind (run row36647Orientation.signs 8 0x21a963a8a296429686a56152a34292a1a9614251324021a9a296429682a591a485946184825443729562a452615292a1a961425181a921a9a296429691a46184a452615292a1a961425181a921a991a461849864a4526152a961425121a981a6429686a591a461a4859461729562a45292a1a961425121a9429691a461849864a452615292a1a961425121a981a6429686a591a4859498649562615292a1a96121a986a591a4859498649562615292a1a96191a421a46152a961425186a521a48594986461524251429686a521a485949864956292a1425121a9927686a5617591a476948594a96498649564)) = box36647_9_gram721_run0 := by decide +kernel

private def box36647_9_gram721_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram721_run0.bind (run row36647Orientation.signs 8 0x21a963a8a296429686a56152a34292a1a9614251324021a9a296429682a591a485946184825443729562a452615292a1a961425181a921a9a296429691a46184a452615292a1a961425181a921a991a461849864a4526152a961425121a981a6429686a591a461a4859461729562a45292a1a961425121a9429691a461849864a452615292a1a961425121a981a6429686a591a4859498649562615292a1a96121a986a591a4859498649562615292a1a96191a421a46152a961425186a521a48594986461524251429686a521a485949864956292a1425121a99276))).map Grid.toRows)
private def box36647_9_gram721_run8 : Option (Grid 11) := box36647_9_gram721_run8Rows.map Grid.ofRows
private theorem box36647_9_gram721_run8_eq : (box36647_9_gram721_run0.bind (run row36647Orientation.signs 8 0x21a963a8a296429686a56152a34292a1a9614251324021a9a296429682a591a485946184825443729562a452615292a1a961425181a921a9a296429691a46184a452615292a1a961425181a921a991a461849864a4526152a961425121a981a6429686a591a461a4859461729562a45292a1a961425121a9429691a461849864a452615292a1a961425121a981a6429686a591a4859498649562615292a1a96121a986a591a4859498649562615292a1a96191a421a46152a961425186a521a48594986461524251429686a521a485949864956292a1425121a99276)) = box36647_9_gram721_run8 := by decide +kernel

private def box36647_9_gram721_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram721_run8.bind (run row36647Orientation.signs 8 0x21a963a8a296429686a56152a34292a1a9614251324021a9a296429682a591a485946184825443729562a452615292a1a961425181a921a9a296429691a46184a452615292a1a961425181a921a991a461849864a4526152a961425121a981a6429686a591a461a4859461729562a45292a1a961425121a9429691a461849864a452615292a1a961425121a981a6429686a591a4859498649562615292a1a96121a986a591a4859498649562615292a1a96191a421a46152a961425186a521a48594986461524251429686a5))).map Grid.toRows)
private def box36647_9_gram721_run16 : Option (Grid 11) := box36647_9_gram721_run16Rows.map Grid.ofRows
private theorem box36647_9_gram721_run16_eq : (box36647_9_gram721_run8.bind (run row36647Orientation.signs 8 0x21a963a8a296429686a56152a34292a1a9614251324021a9a296429682a591a485946184825443729562a452615292a1a961425181a921a9a296429691a46184a452615292a1a961425181a921a991a461849864a4526152a961425121a981a6429686a591a461a4859461729562a45292a1a961425121a9429691a461849864a452615292a1a961425121a981a6429686a591a4859498649562615292a1a96121a986a591a4859498649562615292a1a96191a421a46152a961425186a521a48594986461524251429686a5)) = box36647_9_gram721_run16 := by decide +kernel

private def box36647_9_gram721_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram721_run16.bind (run row36647Orientation.signs 8 0x21a963a8a296429686a56152a34292a1a9614251324021a9a296429682a591a485946184825443729562a452615292a1a961425181a921a9a296429691a46184a452615292a1a961425181a921a991a461849864a4526152a961425121a981a6429686a591a461a4859461729562a45292a1a961425121a9429691a461849864a452615292a1a961425121a981a6429686a591a4859498649562615292a1a96121a986a591a4859498649562615292a1a96191a421a46152a9614251))).map Grid.toRows)
private def box36647_9_gram721_run24 : Option (Grid 11) := box36647_9_gram721_run24Rows.map Grid.ofRows
private theorem box36647_9_gram721_run24_eq : (box36647_9_gram721_run16.bind (run row36647Orientation.signs 8 0x21a963a8a296429686a56152a34292a1a9614251324021a9a296429682a591a485946184825443729562a452615292a1a961425181a921a9a296429691a46184a452615292a1a961425181a921a991a461849864a4526152a961425121a981a6429686a591a461a4859461729562a45292a1a961425121a9429691a461849864a452615292a1a961425121a981a6429686a591a4859498649562615292a1a96121a986a591a4859498649562615292a1a96191a421a46152a9614251)) = box36647_9_gram721_run24 := by decide +kernel

private def box36647_9_gram721_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram721_run24.bind (run row36647Orientation.signs 8 0x21a963a8a296429686a56152a34292a1a9614251324021a9a296429682a591a485946184825443729562a452615292a1a961425181a921a9a296429691a46184a452615292a1a961425181a921a991a461849864a4526152a961425121a981a6429686a591a461a4859461729562a45292a1a961425121a9429691a461849864a452615292a1a961425121a981a6429686a591a4859498649562615292a1a96121a986a591a4859498649562))).map Grid.toRows)
private def box36647_9_gram721_run32 : Option (Grid 11) := box36647_9_gram721_run32Rows.map Grid.ofRows
private theorem box36647_9_gram721_run32_eq : (box36647_9_gram721_run24.bind (run row36647Orientation.signs 8 0x21a963a8a296429686a56152a34292a1a9614251324021a9a296429682a591a485946184825443729562a452615292a1a961425181a921a9a296429691a46184a452615292a1a961425181a921a991a461849864a4526152a961425121a981a6429686a591a461a4859461729562a45292a1a961425121a9429691a461849864a452615292a1a961425121a981a6429686a591a4859498649562615292a1a96121a986a591a4859498649562)) = box36647_9_gram721_run32 := by decide +kernel

private def box36647_9_gram721_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram721_run32.bind (run row36647Orientation.signs 8 0x21a963a8a296429686a56152a34292a1a9614251324021a9a296429682a591a485946184825443729562a452615292a1a961425181a921a9a296429691a46184a452615292a1a961425181a921a991a461849864a4526152a961425121a981a6429686a591a461a4859461729562a45292a1a961425121a9429691a461849864a452615292a1a961425121a981a6429686a591a48594986495626152))).map Grid.toRows)
private def box36647_9_gram721_run40 : Option (Grid 11) := box36647_9_gram721_run40Rows.map Grid.ofRows
private theorem box36647_9_gram721_run40_eq : (box36647_9_gram721_run32.bind (run row36647Orientation.signs 8 0x21a963a8a296429686a56152a34292a1a9614251324021a9a296429682a591a485946184825443729562a452615292a1a961425181a921a9a296429691a46184a452615292a1a961425181a921a991a461849864a4526152a961425121a981a6429686a591a461a4859461729562a45292a1a961425121a9429691a461849864a452615292a1a961425121a981a6429686a591a48594986495626152)) = box36647_9_gram721_run40 := by decide +kernel

private def box36647_9_gram721_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram721_run40.bind (run row36647Orientation.signs 8 0x21a963a8a296429686a56152a34292a1a9614251324021a9a296429682a591a485946184825443729562a452615292a1a961425181a921a9a296429691a46184a452615292a1a961425181a921a991a461849864a4526152a961425121a981a6429686a591a461a4859461729562a45292a1a961425121a9429691a461849864a452615292a1a961425121a9))).map Grid.toRows)
private def box36647_9_gram721_run48 : Option (Grid 11) := box36647_9_gram721_run48Rows.map Grid.ofRows
private theorem box36647_9_gram721_run48_eq : (box36647_9_gram721_run40.bind (run row36647Orientation.signs 8 0x21a963a8a296429686a56152a34292a1a9614251324021a9a296429682a591a485946184825443729562a452615292a1a961425181a921a9a296429691a46184a452615292a1a961425181a921a991a461849864a4526152a961425121a981a6429686a591a461a4859461729562a45292a1a961425121a9429691a461849864a452615292a1a961425121a9)) = box36647_9_gram721_run48 := by decide +kernel

private def box36647_9_gram721_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram721_run48.bind (run row36647Orientation.signs 8 0x21a963a8a296429686a56152a34292a1a9614251324021a9a296429682a591a485946184825443729562a452615292a1a961425181a921a9a296429691a46184a452615292a1a961425181a921a991a461849864a4526152a961425121a981a6429686a591a461a4859461729562a45292a1a961425121a9429691a4))).map Grid.toRows)
private def box36647_9_gram721_run56 : Option (Grid 11) := box36647_9_gram721_run56Rows.map Grid.ofRows
private theorem box36647_9_gram721_run56_eq : (box36647_9_gram721_run48.bind (run row36647Orientation.signs 8 0x21a963a8a296429686a56152a34292a1a9614251324021a9a296429682a591a485946184825443729562a452615292a1a961425181a921a9a296429691a46184a452615292a1a961425181a921a991a461849864a4526152a961425121a981a6429686a591a461a4859461729562a45292a1a961425121a9429691a4)) = box36647_9_gram721_run56 := by decide +kernel

private def box36647_9_gram721_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram721_run56.bind (run row36647Orientation.signs 8 0x21a963a8a296429686a56152a34292a1a9614251324021a9a296429682a591a485946184825443729562a452615292a1a961425181a921a9a296429691a46184a452615292a1a961425181a921a991a461849864a4526152a961425121a981a6429686a591a461a485946172))).map Grid.toRows)
private def box36647_9_gram721_run64 : Option (Grid 11) := box36647_9_gram721_run64Rows.map Grid.ofRows
private theorem box36647_9_gram721_run64_eq : (box36647_9_gram721_run56.bind (run row36647Orientation.signs 8 0x21a963a8a296429686a56152a34292a1a9614251324021a9a296429682a591a485946184825443729562a452615292a1a961425181a921a9a296429691a46184a452615292a1a961425181a921a991a461849864a4526152a961425121a981a6429686a591a461a485946172)) = box36647_9_gram721_run64 := by decide +kernel

private def box36647_9_gram721_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram721_run64.bind (run row36647Orientation.signs 8 0x21a963a8a296429686a56152a34292a1a9614251324021a9a296429682a591a485946184825443729562a452615292a1a961425181a921a9a296429691a46184a452615292a1a961425181a921a991a461849864a4526152a9614251))).map Grid.toRows)
private def box36647_9_gram721_run72 : Option (Grid 11) := box36647_9_gram721_run72Rows.map Grid.ofRows
private theorem box36647_9_gram721_run72_eq : (box36647_9_gram721_run64.bind (run row36647Orientation.signs 8 0x21a963a8a296429686a56152a34292a1a9614251324021a9a296429682a591a485946184825443729562a452615292a1a961425181a921a9a296429691a46184a452615292a1a961425181a921a991a461849864a4526152a9614251)) = box36647_9_gram721_run72 := by decide +kernel

private def box36647_9_gram721_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram721_run72.bind (run row36647Orientation.signs 8 0x21a963a8a296429686a56152a34292a1a9614251324021a9a296429682a591a485946184825443729562a452615292a1a961425181a921a9a296429691a46184a452615292a1a961425181a9))).map Grid.toRows)
private def box36647_9_gram721_run80 : Option (Grid 11) := box36647_9_gram721_run80Rows.map Grid.ofRows
private theorem box36647_9_gram721_run80_eq : (box36647_9_gram721_run72.bind (run row36647Orientation.signs 8 0x21a963a8a296429686a56152a34292a1a9614251324021a9a296429682a591a485946184825443729562a452615292a1a961425181a921a9a296429691a46184a452615292a1a961425181a9)) = box36647_9_gram721_run80 := by decide +kernel

private def box36647_9_gram721_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram721_run80.bind (run row36647Orientation.signs 8 0x21a963a8a296429686a56152a34292a1a9614251324021a9a296429682a591a485946184825443729562a452615292a1a961425181a921a9a2964296))).map Grid.toRows)
private def box36647_9_gram721_run88 : Option (Grid 11) := box36647_9_gram721_run88Rows.map Grid.ofRows
private theorem box36647_9_gram721_run88_eq : (box36647_9_gram721_run80.bind (run row36647Orientation.signs 8 0x21a963a8a296429686a56152a34292a1a9614251324021a9a296429682a591a485946184825443729562a452615292a1a961425181a921a9a2964296)) = box36647_9_gram721_run88 := by decide +kernel

private def box36647_9_gram721_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram721_run88.bind (run row36647Orientation.signs 8 0x21a963a8a296429686a56152a34292a1a9614251324021a9a296429682a591a485946184825443729562a452))).map Grid.toRows)
private def box36647_9_gram721_run96 : Option (Grid 11) := box36647_9_gram721_run96Rows.map Grid.ofRows
private theorem box36647_9_gram721_run96_eq : (box36647_9_gram721_run88.bind (run row36647Orientation.signs 8 0x21a963a8a296429686a56152a34292a1a9614251324021a9a296429682a591a485946184825443729562a452)) = box36647_9_gram721_run96 := by decide +kernel

private def box36647_9_gram721_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram721_run96.bind (run row36647Orientation.signs 8 0x21a963a8a296429686a56152a34292a1a9614251324021a9a2964296))).map Grid.toRows)
private def box36647_9_gram721_run104 : Option (Grid 11) := box36647_9_gram721_run104Rows.map Grid.ofRows
private theorem box36647_9_gram721_run104_eq : (box36647_9_gram721_run96.bind (run row36647Orientation.signs 8 0x21a963a8a296429686a56152a34292a1a9614251324021a9a2964296)) = box36647_9_gram721_run104 := by decide +kernel

private def box36647_9_gram721_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram721_run104.bind (run row36647Orientation.signs 6 0x21a963a8a296429686a56152))).map Grid.toRows)
private def box36647_9_gram721_run112 : Option (Grid 11) := box36647_9_gram721_run112Rows.map Grid.ofRows
private theorem box36647_9_gram721_run112_eq : (box36647_9_gram721_run104.bind (run row36647Orientation.signs 6 0x21a963a8a296429686a56152)) = box36647_9_gram721_run112 := by decide +kernel

private theorem box36647_9_gram721_run : box36647_9_gram719_right.bind (run row36647Orientation.signs 118 0x21a963a8a296429686a56152a34292a1a9614251324021a9a296429682a591a485946184825443729562a452615292a1a961425181a921a9a296429691a46184a452615292a1a961425181a921a991a461849864a4526152a961425121a981a6429686a591a461a4859461729562a45292a1a961425121a9429691a461849864a452615292a1a961425121a981a6429686a591a4859498649562615292a1a96121a986a591a4859498649562615292a1a96191a421a46152a961425186a521a48594986461524251429686a521a485949864956292a1425121a9927686a5617591a476948594a96498649564) = box36647_9_gram721_run112 :=
  run_from_eq row36647Orientation.signs 8 110 0x21a963a8a296429686a56152a34292a1a9614251324021a9a296429682a591a485946184825443729562a452615292a1a961425181a921a9a296429691a46184a452615292a1a961425181a921a991a461849864a4526152a961425121a981a6429686a591a461a4859461729562a45292a1a961425121a9429691a461849864a452615292a1a961425121a981a6429686a591a4859498649562615292a1a96121a986a591a4859498649562615292a1a96191a421a46152a961425186a521a48594986461524251429686a521a485949864956292a1425121a9927686a5617591a476948594a96498649564 box36647_9_gram721_run0_eq (run_from_eq row36647Orientation.signs 8 102 0x21a963a8a296429686a56152a34292a1a9614251324021a9a296429682a591a485946184825443729562a452615292a1a961425181a921a9a296429691a46184a452615292a1a961425181a921a991a461849864a4526152a961425121a981a6429686a591a461a4859461729562a45292a1a961425121a9429691a461849864a452615292a1a961425121a981a6429686a591a4859498649562615292a1a96121a986a591a4859498649562615292a1a96191a421a46152a961425186a521a48594986461524251429686a521a485949864956292a1425121a99276 box36647_9_gram721_run8_eq (run_from_eq row36647Orientation.signs 8 94 0x21a963a8a296429686a56152a34292a1a9614251324021a9a296429682a591a485946184825443729562a452615292a1a961425181a921a9a296429691a46184a452615292a1a961425181a921a991a461849864a4526152a961425121a981a6429686a591a461a4859461729562a45292a1a961425121a9429691a461849864a452615292a1a961425121a981a6429686a591a4859498649562615292a1a96121a986a591a4859498649562615292a1a96191a421a46152a961425186a521a48594986461524251429686a5 box36647_9_gram721_run16_eq (run_from_eq row36647Orientation.signs 8 86 0x21a963a8a296429686a56152a34292a1a9614251324021a9a296429682a591a485946184825443729562a452615292a1a961425181a921a9a296429691a46184a452615292a1a961425181a921a991a461849864a4526152a961425121a981a6429686a591a461a4859461729562a45292a1a961425121a9429691a461849864a452615292a1a961425121a981a6429686a591a4859498649562615292a1a96121a986a591a4859498649562615292a1a96191a421a46152a9614251 box36647_9_gram721_run24_eq (run_from_eq row36647Orientation.signs 8 78 0x21a963a8a296429686a56152a34292a1a9614251324021a9a296429682a591a485946184825443729562a452615292a1a961425181a921a9a296429691a46184a452615292a1a961425181a921a991a461849864a4526152a961425121a981a6429686a591a461a4859461729562a45292a1a961425121a9429691a461849864a452615292a1a961425121a981a6429686a591a4859498649562615292a1a96121a986a591a4859498649562 box36647_9_gram721_run32_eq (run_from_eq row36647Orientation.signs 8 70 0x21a963a8a296429686a56152a34292a1a9614251324021a9a296429682a591a485946184825443729562a452615292a1a961425181a921a9a296429691a46184a452615292a1a961425181a921a991a461849864a4526152a961425121a981a6429686a591a461a4859461729562a45292a1a961425121a9429691a461849864a452615292a1a961425121a981a6429686a591a48594986495626152 box36647_9_gram721_run40_eq (run_from_eq row36647Orientation.signs 8 62 0x21a963a8a296429686a56152a34292a1a9614251324021a9a296429682a591a485946184825443729562a452615292a1a961425181a921a9a296429691a46184a452615292a1a961425181a921a991a461849864a4526152a961425121a981a6429686a591a461a4859461729562a45292a1a961425121a9429691a461849864a452615292a1a961425121a9 box36647_9_gram721_run48_eq (run_from_eq row36647Orientation.signs 8 54 0x21a963a8a296429686a56152a34292a1a9614251324021a9a296429682a591a485946184825443729562a452615292a1a961425181a921a9a296429691a46184a452615292a1a961425181a921a991a461849864a4526152a961425121a981a6429686a591a461a4859461729562a45292a1a961425121a9429691a4 box36647_9_gram721_run56_eq (run_from_eq row36647Orientation.signs 8 46 0x21a963a8a296429686a56152a34292a1a9614251324021a9a296429682a591a485946184825443729562a452615292a1a961425181a921a9a296429691a46184a452615292a1a961425181a921a991a461849864a4526152a961425121a981a6429686a591a461a485946172 box36647_9_gram721_run64_eq (run_from_eq row36647Orientation.signs 8 38 0x21a963a8a296429686a56152a34292a1a9614251324021a9a296429682a591a485946184825443729562a452615292a1a961425181a921a9a296429691a46184a452615292a1a961425181a921a991a461849864a4526152a9614251 box36647_9_gram721_run72_eq (run_from_eq row36647Orientation.signs 8 30 0x21a963a8a296429686a56152a34292a1a9614251324021a9a296429682a591a485946184825443729562a452615292a1a961425181a921a9a296429691a46184a452615292a1a961425181a9 box36647_9_gram721_run80_eq (run_from_eq row36647Orientation.signs 8 22 0x21a963a8a296429686a56152a34292a1a9614251324021a9a296429682a591a485946184825443729562a452615292a1a961425181a921a9a2964296 box36647_9_gram721_run88_eq (run_from_eq row36647Orientation.signs 8 14 0x21a963a8a296429686a56152a34292a1a9614251324021a9a296429682a591a485946184825443729562a452 box36647_9_gram721_run96_eq (run_from_eq row36647Orientation.signs 8 6 0x21a963a8a296429686a56152a34292a1a9614251324021a9a2964296 box36647_9_gram721_run104_eq (box36647_9_gram721_run112_eq))))))))))))))

private def box36647_9_gram721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram721_run112 0 0 4 5 (173368048372834) false).map Grid.toRows)
private def box36647_9_gram721_left : Option (Grid 11) := box36647_9_gram721_leftRows.map Grid.ofRows
private theorem box36647_9_gram721_left_eq : splitChild? row36647Orientation.signs box36647_9_gram721_run112 0 0 4 5 (173368048372834) false = box36647_9_gram721_left := by decide +kernel

private def box36647_9_gram721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram721_run112 0 0 4 5 (173368048372834) true).map Grid.toRows)
private def box36647_9_gram721_right : Option (Grid 11) := box36647_9_gram721_rightRows.map Grid.ofRows
private theorem box36647_9_gram721_right_eq : splitChild? row36647Orientation.signs box36647_9_gram721_run112 0 0 4 5 (173368048372834) true = box36647_9_gram721_right := by decide +kernel

private def box36647_9_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram721_left.bind (run row36647Orientation.signs 8 0x3120321021a932a882a69276317686a5a26591a48594a29482547154a492637295627462a45264526152984276426542a34292a1a96142513120))).map Grid.toRows)
private def box36647_9_gram722_run0 : Option (Grid 11) := box36647_9_gram722_run0Rows.map Grid.ofRows
private theorem box36647_9_gram722_run0_eq : (box36647_9_gram721_left.bind (run row36647Orientation.signs 8 0x3120321021a932a882a69276317686a5a26591a48594a29482547154a492637295627462a45264526152984276426542a34292a1a96142513120)) = box36647_9_gram722_run0 := by decide +kernel

private def box36647_9_gram722_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram722_run0.bind (run row36647Orientation.signs 8 0x3120321021a932a882a69276317686a5a26591a48594a29482547154a492637295627462a45264526152))).map Grid.toRows)
private def box36647_9_gram722_run8 : Option (Grid 11) := box36647_9_gram722_run8Rows.map Grid.ofRows
private theorem box36647_9_gram722_run8_eq : (box36647_9_gram722_run0.bind (run row36647Orientation.signs 8 0x3120321021a932a882a69276317686a5a26591a48594a29482547154a492637295627462a45264526152)) = box36647_9_gram722_run8 := by decide +kernel

private def box36647_9_gram722_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram722_run8.bind (run row36647Orientation.signs 8 0x3120321021a932a882a69276317686a5a26591a48594a2948254))).map Grid.toRows)
private def box36647_9_gram722_run16 : Option (Grid 11) := box36647_9_gram722_run16Rows.map Grid.ofRows
private theorem box36647_9_gram722_run16_eq : (box36647_9_gram722_run8.bind (run row36647Orientation.signs 8 0x3120321021a932a882a69276317686a5a26591a48594a2948254)) = box36647_9_gram722_run16 := by decide +kernel

private def box36647_9_gram722_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram722_run16.bind (run row36647Orientation.signs 5 0x3120321021a932a882a6))).map Grid.toRows)
private def box36647_9_gram722_run24 : Option (Grid 11) := box36647_9_gram722_run24Rows.map Grid.ofRows
private theorem box36647_9_gram722_run24_eq : (box36647_9_gram722_run16.bind (run row36647Orientation.signs 5 0x3120321021a932a882a6)) = box36647_9_gram722_run24 := by decide +kernel

private theorem box36647_9_gram722_run : box36647_9_gram721_left.bind (run row36647Orientation.signs 29 0x3120321021a932a882a69276317686a5a26591a48594a29482547154a492637295627462a45264526152984276426542a34292a1a96142513120) = box36647_9_gram722_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x3120321021a932a882a69276317686a5a26591a48594a29482547154a492637295627462a45264526152984276426542a34292a1a96142513120 box36647_9_gram722_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x3120321021a932a882a69276317686a5a26591a48594a29482547154a492637295627462a45264526152 box36647_9_gram722_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x3120321021a932a882a69276317686a5a26591a48594a2948254 box36647_9_gram722_run16_eq (box36647_9_gram722_run24_eq)))

def box36647_9_gram722 : Tree 11 := .close 29 0x3120321021a932a882a69276317686a5a26591a48594a29482547154a492637295627462a45264526152984276426542a34292a1a96142513120
private theorem box36647_9_gram722_checked : box36647_9_gram722.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram721_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram722_run (by decide +kernel)

private def box36647_9_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram721_right.bind (run row36647Orientation.signs 1 0x6054))).map Grid.toRows)
private def box36647_9_gram723_run0 : Option (Grid 11) := box36647_9_gram723_run0Rows.map Grid.ofRows
private theorem box36647_9_gram723_run0_eq : (box36647_9_gram721_right.bind (run row36647Orientation.signs 1 0x6054)) = box36647_9_gram723_run0 := by decide +kernel

private theorem box36647_9_gram723_run : box36647_9_gram721_right.bind (run row36647Orientation.signs 1 0x6054) = box36647_9_gram723_run0 :=
  box36647_9_gram723_run0_eq

def box36647_9_gram723 : Tree 11 := .close 1 0x6054
private theorem box36647_9_gram723_checked : box36647_9_gram723.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram721_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram723_run (by decide +kernel)

def box36647_9_gram721 : Tree 11 := .split 118 0x21a963a8a296429686a56152a34292a1a9614251324021a9a296429682a591a485946184825443729562a452615292a1a961425181a921a9a296429691a46184a452615292a1a961425181a921a991a461849864a4526152a961425121a981a6429686a591a461a4859461729562a45292a1a961425121a9429691a461849864a452615292a1a961425121a981a6429686a591a4859498649562615292a1a96121a986a591a4859498649562615292a1a96191a421a46152a961425186a521a48594986461524251429686a521a485949864956292a1425121a9927686a5617591a476948594a96498649564 4 5 (173368048372834) box36647_9_gram722 box36647_9_gram723
private theorem box36647_9_gram721_checked : box36647_9_gram721.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram719_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram721_run box36647_9_gram721_left_eq box36647_9_gram721_right_eq box36647_9_gram722_checked box36647_9_gram723_checked

def box36647_9_gram719 : Tree 11 := .split 8 0x9154715471a295a642a57465a2658654 4 6 (-140955007861027) box36647_9_gram720 box36647_9_gram721
private theorem box36647_9_gram719_checked : box36647_9_gram719.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram707_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram719_run box36647_9_gram719_left_eq box36647_9_gram719_right_eq box36647_9_gram720_checked box36647_9_gram721_checked

def box36647_9_gram707 : Tree 11 := .split 8 0x40512150915495415041a45140515041 5 6 (148219712155363) box36647_9_gram708 box36647_9_gram719
theorem box36647_9_gram707_checked : box36647_9_gram707.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram663_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram707_run box36647_9_gram707_left_eq box36647_9_gram707_right_eq box36647_9_gram708_checked box36647_9_gram719_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
