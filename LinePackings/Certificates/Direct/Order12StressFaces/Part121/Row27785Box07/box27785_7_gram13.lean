module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box07.Bounds

/-! # Gram checks for row 27785 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram12_left.bind (run row27785Orientation.signs 20 0xa095a940a095a940a095b193a043405195415031b384a05391439043504343515341a15454a35431))).map Grid.toRows)
private def box27785_7_gram13_run0 : Option (Grid 12) := box27785_7_gram13_run0Rows.map Grid.ofRows
private theorem box27785_7_gram13_run0_eq : (box27785_7_gram12_left.bind (run row27785Orientation.signs 20 0xa095a940a095a940a095b193a043405195415031b384a05391439043504343515341a15454a35431)) = box27785_7_gram13_run0 := by decide +kernel

private theorem box27785_7_gram13_run : box27785_7_gram12_left.bind (run row27785Orientation.signs 20 0xa095a940a095a940a095b193a043405195415031b384a05391439043504343515341a15454a35431) = box27785_7_gram13_run0 :=
  box27785_7_gram13_run0_eq

private def box27785_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram13_run0 0 0 4 8 (-86032437213847) false).map Grid.toRows)
private def box27785_7_gram13_left : Option (Grid 12) := box27785_7_gram13_leftRows.map Grid.ofRows
private theorem box27785_7_gram13_left_eq : splitChild? row27785Orientation.signs box27785_7_gram13_run0 0 0 4 8 (-86032437213847) false = box27785_7_gram13_left := by decide +kernel

private def box27785_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram13_run0 0 0 4 8 (-86032437213847) true).map Grid.toRows)
private def box27785_7_gram13_right : Option (Grid 12) := box27785_7_gram13_rightRows.map Grid.ofRows
private theorem box27785_7_gram13_right_eq : splitChild? row27785Orientation.signs box27785_7_gram13_run0 0 0 4 8 (-86032437213847) true = box27785_7_gram13_right := by decide +kernel

private def box27785_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram13_left.bind (run row27785Orientation.signs 4 0x735185a475a4a784))).map Grid.toRows)
private def box27785_7_gram14_run0 : Option (Grid 12) := box27785_7_gram14_run0Rows.map Grid.ofRows
private theorem box27785_7_gram14_run0_eq : (box27785_7_gram13_left.bind (run row27785Orientation.signs 4 0x735185a475a4a784)) = box27785_7_gram14_run0 := by decide +kernel

private theorem box27785_7_gram14_run : box27785_7_gram13_left.bind (run row27785Orientation.signs 4 0x735185a475a4a784) = box27785_7_gram14_run0 :=
  box27785_7_gram14_run0_eq

private def box27785_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram14_run0 0 0 3 4 (69774463753592) false).map Grid.toRows)
private def box27785_7_gram14_left : Option (Grid 12) := box27785_7_gram14_leftRows.map Grid.ofRows
private theorem box27785_7_gram14_left_eq : splitChild? row27785Orientation.signs box27785_7_gram14_run0 0 0 3 4 (69774463753592) false = box27785_7_gram14_left := by decide +kernel

private def box27785_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram14_run0 0 0 3 4 (69774463753592) true).map Grid.toRows)
private def box27785_7_gram14_right : Option (Grid 12) := box27785_7_gram14_rightRows.map Grid.ofRows
private theorem box27785_7_gram14_right_eq : splitChild? row27785Orientation.signs box27785_7_gram14_run0 0 0 3 4 (69774463753592) true = box27785_7_gram14_right := by decide +kernel

private def box27785_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram14_left.bind (run row27785Orientation.signs 3 0x548353415431))).map Grid.toRows)
private def box27785_7_gram15_run0 : Option (Grid 12) := box27785_7_gram15_run0Rows.map Grid.ofRows
private theorem box27785_7_gram15_run0_eq : (box27785_7_gram14_left.bind (run row27785Orientation.signs 3 0x548353415431)) = box27785_7_gram15_run0 := by decide +kernel

private theorem box27785_7_gram15_run : box27785_7_gram14_left.bind (run row27785Orientation.signs 3 0x548353415431) = box27785_7_gram15_run0 :=
  box27785_7_gram15_run0_eq

def box27785_7_gram15 : Tree 12 := .close 3 0x548353415431
private theorem box27785_7_gram15_checked : box27785_7_gram15.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box27785_7_gram15_run (by decide +kernel)

private def box27785_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram14_right.bind (run row27785Orientation.signs 32 0xb187b1766175b765b56276217521218052b6617580a4b593b193b281827152717621752121807520b39852b661a5b5939853984376b2b28182715271a05195415341218082709840a68585a475a471a480a470a4a084a15454a3b19352738043a0518031327073a470a4b384a384a1848543914381434031))).map Grid.toRows)
private def box27785_7_gram16_run0 : Option (Grid 12) := box27785_7_gram16_run0Rows.map Grid.ofRows
private theorem box27785_7_gram16_run0_eq : (box27785_7_gram14_right.bind (run row27785Orientation.signs 32 0xb187b1766175b765b56276217521218052b6617580a4b593b193b281827152717621752121807520b39852b661a5b5939853984376b2b28182715271a05195415341218082709840a68585a475a471a480a470a4a084a15454a3b19352738043a0518031327073a470a4b384a384a1848543914381434031)) = box27785_7_gram16_run0 := by decide +kernel

private def box27785_7_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram16_run0.bind (run row27785Orientation.signs 28 0xb187b1766175b765b56276217521218052b6617580a4b593b193b281827152717621752121807520b39852b661a5b5939853984376b2b281))).map Grid.toRows)
private def box27785_7_gram16_run32 : Option (Grid 12) := box27785_7_gram16_run32Rows.map Grid.ofRows
private theorem box27785_7_gram16_run32_eq : (box27785_7_gram16_run0.bind (run row27785Orientation.signs 28 0xb187b1766175b765b56276217521218052b6617580a4b593b193b281827152717621752121807520b39852b661a5b5939853984376b2b281)) = box27785_7_gram16_run32 := by decide +kernel

private theorem box27785_7_gram16_run : box27785_7_gram14_right.bind (run row27785Orientation.signs 60 0xb187b1766175b765b56276217521218052b6617580a4b593b193b281827152717621752121807520b39852b661a5b5939853984376b2b28182715271a05195415341218082709840a68585a475a471a480a470a4a084a15454a3b19352738043a0518031327073a470a4b384a384a1848543914381434031) = box27785_7_gram16_run32 :=
  run_from_eq row27785Orientation.signs 32 28 0xb187b1766175b765b56276217521218052b6617580a4b593b193b281827152717621752121807520b39852b661a5b5939853984376b2b28182715271a05195415341218082709840a68585a475a471a480a470a4a084a15454a3b19352738043a0518031327073a470a4b384a384a1848543914381434031 box27785_7_gram16_run0_eq (box27785_7_gram16_run32_eq)

def box27785_7_gram16 : Tree 12 := .close 60 0xb187b1766175b765b56276217521218052b6617580a4b593b193b281827152717621752121807520b39852b661a5b5939853984376b2b28182715271a05195415341218082709840a68585a475a471a480a470a4a084a15454a3b19352738043a0518031327073a470a4b384a384a1848543914381434031
private theorem box27785_7_gram16_checked : box27785_7_gram16.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box27785_7_gram16_run (by decide +kernel)

def box27785_7_gram14 : Tree 12 := .split 4 0x735185a475a4a784 3 4 (69774463753592) box27785_7_gram15 box27785_7_gram16
private theorem box27785_7_gram14_checked : box27785_7_gram14.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box27785_7_gram14_run box27785_7_gram14_left_eq box27785_7_gram14_right_eq box27785_7_gram15_checked box27785_7_gram16_checked

private def box27785_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram13_right.bind (run row27785Orientation.signs 32 0xb785b76585a475a4b5935483b562b2818271527195415341762185217521218052b6b276b176b375617585a475a471a480a47584a154b593b1938193548398539843854391438043b562b2818271527173514351a05140519541534176212180b39852b6b27661a585a475a471a480a4a184a154b593b193819354839853984391438043b28182714351a051954153412180b39885a471a4a184a1548193809354839853827121808270984085a471a480a470a4a7847584b184a184a08485438043))).map Grid.toRows)
private def box27785_7_gram17_run0 : Option (Grid 12) := box27785_7_gram17_run0Rows.map Grid.ofRows
private theorem box27785_7_gram17_run0_eq : (box27785_7_gram13_right.bind (run row27785Orientation.signs 32 0xb785b76585a475a4b5935483b562b2818271527195415341762185217521218052b6b276b176b375617585a475a471a480a47584a154b593b1938193548398539843854391438043b562b2818271527173514351a05140519541534176212180b39852b6b27661a585a475a471a480a4a184a154b593b193819354839853984391438043b28182714351a051954153412180b39885a471a4a184a1548193809354839853827121808270984085a471a480a470a4a7847584b184a184a08485438043)) = box27785_7_gram17_run0 := by decide +kernel

private def box27785_7_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram17_run0.bind (run row27785Orientation.signs 32 0xb785b76585a475a4b5935483b562b2818271527195415341762185217521218052b6b276b176b375617585a475a471a480a47584a154b593b1938193548398539843854391438043b562b2818271527173514351a05140519541534176212180b39852b6b27661a585a475a471a480a4a184a154b593b19381935483985398439143))).map Grid.toRows)
private def box27785_7_gram17_run32 : Option (Grid 12) := box27785_7_gram17_run32Rows.map Grid.ofRows
private theorem box27785_7_gram17_run32_eq : (box27785_7_gram17_run0.bind (run row27785Orientation.signs 32 0xb785b76585a475a4b5935483b562b2818271527195415341762185217521218052b6b276b176b375617585a475a471a480a47584a154b593b1938193548398539843854391438043b562b2818271527173514351a05140519541534176212180b39852b6b27661a585a475a471a480a4a184a154b593b19381935483985398439143)) = box27785_7_gram17_run32 := by decide +kernel

private def box27785_7_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram17_run32.bind (run row27785Orientation.signs 32 0xb785b76585a475a4b5935483b562b2818271527195415341762185217521218052b6b276b176b375617585a475a471a480a47584a154b593b1938193548398539843))).map Grid.toRows)
private def box27785_7_gram17_run64 : Option (Grid 12) := box27785_7_gram17_run64Rows.map Grid.ofRows
private theorem box27785_7_gram17_run64_eq : (box27785_7_gram17_run32.bind (run row27785Orientation.signs 32 0xb785b76585a475a4b5935483b562b2818271527195415341762185217521218052b6b276b176b375617585a475a471a480a47584a154b593b1938193548398539843)) = box27785_7_gram17_run64 := by decide +kernel

private def box27785_7_gram17_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram17_run64.bind (run row27785Orientation.signs 1 0xb785))).map Grid.toRows)
private def box27785_7_gram17_run96 : Option (Grid 12) := box27785_7_gram17_run96Rows.map Grid.ofRows
private theorem box27785_7_gram17_run96_eq : (box27785_7_gram17_run64.bind (run row27785Orientation.signs 1 0xb785)) = box27785_7_gram17_run96 := by decide +kernel

private theorem box27785_7_gram17_run : box27785_7_gram13_right.bind (run row27785Orientation.signs 97 0xb785b76585a475a4b5935483b562b2818271527195415341762185217521218052b6b276b176b375617585a475a471a480a47584a154b593b1938193548398539843854391438043b562b2818271527173514351a05140519541534176212180b39852b6b27661a585a475a471a480a4a184a154b593b193819354839853984391438043b28182714351a051954153412180b39885a471a4a184a1548193809354839853827121808270984085a471a480a470a4a7847584b184a184a08485438043) = box27785_7_gram17_run96 :=
  run_from_eq row27785Orientation.signs 32 65 0xb785b76585a475a4b5935483b562b2818271527195415341762185217521218052b6b276b176b375617585a475a471a480a47584a154b593b1938193548398539843854391438043b562b2818271527173514351a05140519541534176212180b39852b6b27661a585a475a471a480a4a184a154b593b193819354839853984391438043b28182714351a051954153412180b39885a471a4a184a1548193809354839853827121808270984085a471a480a470a4a7847584b184a184a08485438043 box27785_7_gram17_run0_eq (run_from_eq row27785Orientation.signs 32 33 0xb785b76585a475a4b5935483b562b2818271527195415341762185217521218052b6b276b176b375617585a475a471a480a47584a154b593b1938193548398539843854391438043b562b2818271527173514351a05140519541534176212180b39852b6b27661a585a475a471a480a4a184a154b593b19381935483985398439143 box27785_7_gram17_run32_eq (run_from_eq row27785Orientation.signs 32 1 0xb785b76585a475a4b5935483b562b2818271527195415341762185217521218052b6b276b176b375617585a475a471a480a47584a154b593b1938193548398539843 box27785_7_gram17_run64_eq (box27785_7_gram17_run96_eq)))

def box27785_7_gram17 : Tree 12 := .close 97 0xb785b76585a475a4b5935483b562b2818271527195415341762185217521218052b6b276b176b375617585a475a471a480a47584a154b593b1938193548398539843854391438043b562b2818271527173514351a05140519541534176212180b39852b6b27661a585a475a471a480a4a184a154b593b193819354839853984391438043b28182714351a051954153412180b39885a471a4a184a1548193809354839853827121808270984085a471a480a470a4a7847584b184a184a08485438043
private theorem box27785_7_gram17_checked : box27785_7_gram17.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box27785_7_gram17_run (by decide +kernel)

def box27785_7_gram13 : Tree 12 := .split 20 0xa095a940a095a940a095b193a043405195415031b384a05391439043504343515341a15454a35431 4 8 (-86032437213847) box27785_7_gram14 box27785_7_gram17
theorem box27785_7_gram13_checked : box27785_7_gram13.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box27785_7_gram13_run box27785_7_gram13_left_eq box27785_7_gram13_right_eq box27785_7_gram14_checked box27785_7_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
