module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box11.Bounds

/-! # Gram checks for row 8291 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box8291_11_gram10_run : box8291_11_gram0_right.bind (run row8291Orientation.signs 0 0x0) = box8291_11_gram0_right :=
  run_from_zero row8291Orientation.signs 0 box8291_11_gram0_right

private def box8291_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_11_gram0_right 0 0 0 4 (77300649208225) false).map Grid.toRows)
private def box8291_11_gram10_left : Option (Grid 12) := box8291_11_gram10_leftRows.map Grid.ofRows
private theorem box8291_11_gram10_left_eq : splitChild? row8291Orientation.signs box8291_11_gram0_right 0 0 0 4 (77300649208225) false = box8291_11_gram10_left := by decide +kernel

private def box8291_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_11_gram0_right 0 0 0 4 (77300649208225) true).map Grid.toRows)
private def box8291_11_gram10_right : Option (Grid 12) := box8291_11_gram10_rightRows.map Grid.ofRows
private theorem box8291_11_gram10_right_eq : splitChild? row8291Orientation.signs box8291_11_gram0_right 0 0 0 4 (77300649208225) true = box8291_11_gram10_right := by decide +kernel

private theorem box8291_11_gram11_run : box8291_11_gram10_left.bind (run row8291Orientation.signs 0 0x0) = box8291_11_gram10_left :=
  run_from_zero row8291Orientation.signs 0 box8291_11_gram10_left

private def box8291_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_11_gram10_left 0 0 0 6 (159830800097917) false).map Grid.toRows)
private def box8291_11_gram11_left : Option (Grid 12) := box8291_11_gram11_leftRows.map Grid.ofRows
private theorem box8291_11_gram11_left_eq : splitChild? row8291Orientation.signs box8291_11_gram10_left 0 0 0 6 (159830800097917) false = box8291_11_gram11_left := by decide +kernel

private def box8291_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_11_gram10_left 0 0 0 6 (159830800097917) true).map Grid.toRows)
private def box8291_11_gram11_right : Option (Grid 12) := box8291_11_gram11_rightRows.map Grid.ofRows
private theorem box8291_11_gram11_right_eq : splitChild? row8291Orientation.signs box8291_11_gram10_left 0 0 0 6 (159830800097917) true = box8291_11_gram11_right := by decide +kernel

private def box8291_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_11_gram11_left.bind (run row8291Orientation.signs 1 0x9062))).map Grid.toRows)
private def box8291_11_gram12_run0 : Option (Grid 12) := box8291_11_gram12_run0Rows.map Grid.ofRows
private theorem box8291_11_gram12_run0_eq : (box8291_11_gram11_left.bind (run row8291Orientation.signs 1 0x9062)) = box8291_11_gram12_run0 := by decide +kernel

private theorem box8291_11_gram12_run : box8291_11_gram11_left.bind (run row8291Orientation.signs 1 0x9062) = box8291_11_gram12_run0 :=
  box8291_11_gram12_run0_eq

private def box8291_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_11_gram12_run0 0 0 0 4 (51398309806661) false).map Grid.toRows)
private def box8291_11_gram12_left : Option (Grid 12) := box8291_11_gram12_leftRows.map Grid.ofRows
private theorem box8291_11_gram12_left_eq : splitChild? row8291Orientation.signs box8291_11_gram12_run0 0 0 0 4 (51398309806661) false = box8291_11_gram12_left := by decide +kernel

private def box8291_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_11_gram12_run0 0 0 0 4 (51398309806661) true).map Grid.toRows)
private def box8291_11_gram12_right : Option (Grid 12) := box8291_11_gram12_rightRows.map Grid.ofRows
private theorem box8291_11_gram12_right_eq : splitChild? row8291Orientation.signs box8291_11_gram12_run0 0 0 0 4 (51398309806661) true = box8291_11_gram12_right := by decide +kernel

private def box8291_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_11_gram12_left.bind (run row8291Orientation.signs 1 0x9041))).map Grid.toRows)
private def box8291_11_gram13_run0 : Option (Grid 12) := box8291_11_gram13_run0Rows.map Grid.ofRows
private theorem box8291_11_gram13_run0_eq : (box8291_11_gram12_left.bind (run row8291Orientation.signs 1 0x9041)) = box8291_11_gram13_run0 := by decide +kernel

private theorem box8291_11_gram13_run : box8291_11_gram12_left.bind (run row8291Orientation.signs 1 0x9041) = box8291_11_gram13_run0 :=
  box8291_11_gram13_run0_eq

private def box8291_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_11_gram13_run0 0 0 0 6 (137441661815780) false).map Grid.toRows)
private def box8291_11_gram13_left : Option (Grid 12) := box8291_11_gram13_leftRows.map Grid.ofRows
private theorem box8291_11_gram13_left_eq : splitChild? row8291Orientation.signs box8291_11_gram13_run0 0 0 0 6 (137441661815780) false = box8291_11_gram13_left := by decide +kernel

private def box8291_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_11_gram13_run0 0 0 0 6 (137441661815780) true).map Grid.toRows)
private def box8291_11_gram13_right : Option (Grid 12) := box8291_11_gram13_rightRows.map Grid.ofRows
private theorem box8291_11_gram13_right_eq : splitChild? row8291Orientation.signs box8291_11_gram13_run0 0 0 0 6 (137441661815780) true = box8291_11_gram13_right := by decide +kernel

private def box8291_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_11_gram13_left.bind (run row8291Orientation.signs 4 0x80a6a064a0949064))).map Grid.toRows)
private def box8291_11_gram14_run0 : Option (Grid 12) := box8291_11_gram14_run0Rows.map Grid.ofRows
private theorem box8291_11_gram14_run0_eq : (box8291_11_gram13_left.bind (run row8291Orientation.signs 4 0x80a6a064a0949064)) = box8291_11_gram14_run0 := by decide +kernel

private theorem box8291_11_gram14_run : box8291_11_gram13_left.bind (run row8291Orientation.signs 4 0x80a6a064a0949064) = box8291_11_gram14_run0 :=
  box8291_11_gram14_run0_eq

private def box8291_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_11_gram14_run0 0 0 0 4 (38447140105879) false).map Grid.toRows)
private def box8291_11_gram14_left : Option (Grid 12) := box8291_11_gram14_leftRows.map Grid.ofRows
private theorem box8291_11_gram14_left_eq : splitChild? row8291Orientation.signs box8291_11_gram14_run0 0 0 0 4 (38447140105879) false = box8291_11_gram14_left := by decide +kernel

private def box8291_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_11_gram14_run0 0 0 0 4 (38447140105879) true).map Grid.toRows)
private def box8291_11_gram14_right : Option (Grid 12) := box8291_11_gram14_rightRows.map Grid.ofRows
private theorem box8291_11_gram14_right_eq : splitChild? row8291Orientation.signs box8291_11_gram14_run0 0 0 0 4 (38447140105879) true = box8291_11_gram14_right := by decide +kernel

private def box8291_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_11_gram14_left.bind (run row8291Orientation.signs 32 0x82b782a68276a2b572b5b2a58764ba8076407540b2407240723074a974b8b487b08780a6a0767064b07350a254a0a760764087a976a9a28650a2b3427690a7408240b09880a67096a28690a4a06470434260824032404310))).map Grid.toRows)
private def box8291_11_gram15_run0 : Option (Grid 12) := box8291_11_gram15_run0Rows.map Grid.ofRows
private theorem box8291_11_gram15_run0_eq : (box8291_11_gram14_left.bind (run row8291Orientation.signs 32 0x82b782a68276a2b572b5b2a58764ba8076407540b2407240723074a974b8b487b08780a6a0767064b07350a254a0a760764087a976a9a28650a2b3427690a7408240b09880a67096a28690a4a06470434260824032404310)) = box8291_11_gram15_run0 := by decide +kernel

private def box8291_11_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_11_gram15_run0.bind (run row8291Orientation.signs 12 0x82b782a68276a2b572b5b2a58764ba8076407540b2407240))).map Grid.toRows)
private def box8291_11_gram15_run32 : Option (Grid 12) := box8291_11_gram15_run32Rows.map Grid.ofRows
private theorem box8291_11_gram15_run32_eq : (box8291_11_gram15_run0.bind (run row8291Orientation.signs 12 0x82b782a68276a2b572b5b2a58764ba8076407540b2407240)) = box8291_11_gram15_run32 := by decide +kernel

private theorem box8291_11_gram15_run : box8291_11_gram14_left.bind (run row8291Orientation.signs 44 0x82b782a68276a2b572b5b2a58764ba8076407540b2407240723074a974b8b487b08780a6a0767064b07350a254a0a760764087a976a9a28650a2b3427690a7408240b09880a67096a28690a4a06470434260824032404310) = box8291_11_gram15_run32 :=
  run_from_eq row8291Orientation.signs 32 12 0x82b782a68276a2b572b5b2a58764ba8076407540b2407240723074a974b8b487b08780a6a0767064b07350a254a0a760764087a976a9a28650a2b3427690a7408240b09880a67096a28690a4a06470434260824032404310 box8291_11_gram15_run0_eq (box8291_11_gram15_run32_eq)

def box8291_11_gram15 : Tree 12 := .close 44 0x82b782a68276a2b572b5b2a58764ba8076407540b2407240723074a974b8b487b08780a6a0767064b07350a254a0a760764087a976a9a28650a2b3427690a7408240b09880a67096a28690a4a06470434260824032404310
private theorem box8291_11_gram15_checked : box8291_11_gram15.checkToFrom row8291Orientation.signs (fun _ => false) box8291_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box8291_11_gram15_run (by decide +kernel)

private def box8291_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_11_gram14_right.bind (run row8291Orientation.signs 9 0x764076a974b87690a7808740704380414310))).map Grid.toRows)
private def box8291_11_gram16_run0 : Option (Grid 12) := box8291_11_gram16_run0Rows.map Grid.ofRows
private theorem box8291_11_gram16_run0_eq : (box8291_11_gram14_right.bind (run row8291Orientation.signs 9 0x764076a974b87690a7808740704380414310)) = box8291_11_gram16_run0 := by decide +kernel

private theorem box8291_11_gram16_run : box8291_11_gram14_right.bind (run row8291Orientation.signs 9 0x764076a974b87690a7808740704380414310) = box8291_11_gram16_run0 :=
  box8291_11_gram16_run0_eq

def box8291_11_gram16 : Tree 12 := .close 9 0x764076a974b87690a7808740704380414310
private theorem box8291_11_gram16_checked : box8291_11_gram16.checkToFrom row8291Orientation.signs (fun _ => false) box8291_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box8291_11_gram16_run (by decide +kernel)

def box8291_11_gram14 : Tree 12 := .split 4 0x80a6a064a0949064 0 4 (38447140105879) box8291_11_gram15 box8291_11_gram16
private theorem box8291_11_gram14_checked : box8291_11_gram14.checkToFrom row8291Orientation.signs (fun _ => false) box8291_11_gram13_left = true :=
  Tree.checkToFrom_split_eq box8291_11_gram14_run box8291_11_gram14_left_eq box8291_11_gram14_right_eq box8291_11_gram15_checked box8291_11_gram16_checked

private def box8291_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_11_gram13_right.bind (run row8291Orientation.signs 3 0x80a6a0645062))).map Grid.toRows)
private def box8291_11_gram17_run0 : Option (Grid 12) := box8291_11_gram17_run0Rows.map Grid.ofRows
private theorem box8291_11_gram17_run0_eq : (box8291_11_gram13_right.bind (run row8291Orientation.signs 3 0x80a6a0645062)) = box8291_11_gram17_run0 := by decide +kernel

private theorem box8291_11_gram17_run : box8291_11_gram13_right.bind (run row8291Orientation.signs 3 0x80a6a0645062) = box8291_11_gram17_run0 :=
  box8291_11_gram17_run0_eq

private def box8291_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_11_gram17_run0 0 0 0 4 (38447140105879) false).map Grid.toRows)
private def box8291_11_gram17_left : Option (Grid 12) := box8291_11_gram17_leftRows.map Grid.ofRows
private theorem box8291_11_gram17_left_eq : splitChild? row8291Orientation.signs box8291_11_gram17_run0 0 0 0 4 (38447140105879) false = box8291_11_gram17_left := by decide +kernel

private def box8291_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_11_gram17_run0 0 0 0 4 (38447140105879) true).map Grid.toRows)
private def box8291_11_gram17_right : Option (Grid 12) := box8291_11_gram17_rightRows.map Grid.ofRows
private theorem box8291_11_gram17_right_eq : splitChild? row8291Orientation.signs box8291_11_gram17_run0 0 0 0 4 (38447140105879) true = box8291_11_gram17_right := by decide +kernel

private def box8291_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_11_gram17_left.bind (run row8291Orientation.signs 11 0x8240806282408062824072307043a041804132404310))).map Grid.toRows)
private def box8291_11_gram18_run0 : Option (Grid 12) := box8291_11_gram18_run0Rows.map Grid.ofRows
private theorem box8291_11_gram18_run0_eq : (box8291_11_gram17_left.bind (run row8291Orientation.signs 11 0x8240806282408062824072307043a041804132404310)) = box8291_11_gram18_run0 := by decide +kernel

private theorem box8291_11_gram18_run : box8291_11_gram17_left.bind (run row8291Orientation.signs 11 0x8240806282408062824072307043a041804132404310) = box8291_11_gram18_run0 :=
  box8291_11_gram18_run0_eq

private def box8291_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_11_gram18_run0 0 0 0 6 (148636230956848) false).map Grid.toRows)
private def box8291_11_gram18_left : Option (Grid 12) := box8291_11_gram18_leftRows.map Grid.ofRows
private theorem box8291_11_gram18_left_eq : splitChild? row8291Orientation.signs box8291_11_gram18_run0 0 0 0 6 (148636230956848) false = box8291_11_gram18_left := by decide +kernel

private def box8291_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_11_gram18_run0 0 0 0 6 (148636230956848) true).map Grid.toRows)
private def box8291_11_gram18_right : Option (Grid 12) := box8291_11_gram18_rightRows.map Grid.ofRows
private theorem box8291_11_gram18_right_eq : splitChild? row8291Orientation.signs box8291_11_gram18_run0 0 0 0 6 (148636230956848) true = box8291_11_gram18_right := by decide +kernel

private def box8291_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_11_gram18_left.bind (run row8291Orientation.signs 13 0x50a885b750a2754087a9a28650a254a0a780824080a6a286a064))).map Grid.toRows)
private def box8291_11_gram19_run0 : Option (Grid 12) := box8291_11_gram19_run0Rows.map Grid.ofRows
private theorem box8291_11_gram19_run0_eq : (box8291_11_gram18_left.bind (run row8291Orientation.signs 13 0x50a885b750a2754087a9a28650a254a0a780824080a6a286a064)) = box8291_11_gram19_run0 := by decide +kernel

private theorem box8291_11_gram19_run : box8291_11_gram18_left.bind (run row8291Orientation.signs 13 0x50a885b750a2754087a9a28650a254a0a780824080a6a286a064) = box8291_11_gram19_run0 :=
  box8291_11_gram19_run0_eq

def box8291_11_gram19 : Tree 12 := .close 13 0x50a885b750a2754087a9a28650a254a0a780824080a6a286a064
private theorem box8291_11_gram19_checked : box8291_11_gram19.checkToFrom row8291Orientation.signs (fun _ => false) box8291_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box8291_11_gram19_run (by decide +kernel)

private def box8291_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_11_gram18_right.bind (run row8291Orientation.signs 32 0x754254707450754075b885b785a67254705454a250a2a0425042653285a07540324087a953b7a28672b542a58294b24365a254a250a2a792b3426342a042b4807540824072403240b097a286b2a542a58294908454a250a28062b052a28642a58294a094904250428240a286928642a58240a28680628240532080a6a064806250626320))).map Grid.toRows)
private def box8291_11_gram20_run0 : Option (Grid 12) := box8291_11_gram20_run0Rows.map Grid.ofRows
private theorem box8291_11_gram20_run0_eq : (box8291_11_gram18_right.bind (run row8291Orientation.signs 32 0x754254707450754075b885b785a67254705454a250a2a0425042653285a07540324087a953b7a28672b542a58294b24365a254a250a2a792b3426342a042b4807540824072403240b097a286b2a542a58294908454a250a28062b052a28642a58294a094904250428240a286928642a58240a28680628240532080a6a064806250626320)) = box8291_11_gram20_run0 := by decide +kernel

private def box8291_11_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_11_gram20_run0.bind (run row8291Orientation.signs 32 0x754254707450754075b885b785a67254705454a250a2a0425042653285a07540324087a953b7a28672b542a58294b24365a254a250a2a792b3426342a042b48075408240))).map Grid.toRows)
private def box8291_11_gram20_run32 : Option (Grid 12) := box8291_11_gram20_run32Rows.map Grid.ofRows
private theorem box8291_11_gram20_run32_eq : (box8291_11_gram20_run0.bind (run row8291Orientation.signs 32 0x754254707450754075b885b785a67254705454a250a2a0425042653285a07540324087a953b7a28672b542a58294b24365a254a250a2a792b3426342a042b48075408240)) = box8291_11_gram20_run32 := by decide +kernel

private def box8291_11_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_11_gram20_run32.bind (run row8291Orientation.signs 2 0x75425470))).map Grid.toRows)
private def box8291_11_gram20_run64 : Option (Grid 12) := box8291_11_gram20_run64Rows.map Grid.ofRows
private theorem box8291_11_gram20_run64_eq : (box8291_11_gram20_run32.bind (run row8291Orientation.signs 2 0x75425470)) = box8291_11_gram20_run64 := by decide +kernel

private theorem box8291_11_gram20_run : box8291_11_gram18_right.bind (run row8291Orientation.signs 66 0x754254707450754075b885b785a67254705454a250a2a0425042653285a07540324087a953b7a28672b542a58294b24365a254a250a2a792b3426342a042b4807540824072403240b097a286b2a542a58294908454a250a28062b052a28642a58294a094904250428240a286928642a58240a28680628240532080a6a064806250626320) = box8291_11_gram20_run64 :=
  run_from_eq row8291Orientation.signs 32 34 0x754254707450754075b885b785a67254705454a250a2a0425042653285a07540324087a953b7a28672b542a58294b24365a254a250a2a792b3426342a042b4807540824072403240b097a286b2a542a58294908454a250a28062b052a28642a58294a094904250428240a286928642a58240a28680628240532080a6a064806250626320 box8291_11_gram20_run0_eq (run_from_eq row8291Orientation.signs 32 2 0x754254707450754075b885b785a67254705454a250a2a0425042653285a07540324087a953b7a28672b542a58294b24365a254a250a2a792b3426342a042b48075408240 box8291_11_gram20_run32_eq (box8291_11_gram20_run64_eq))

def box8291_11_gram20 : Tree 12 := .close 66 0x754254707450754075b885b785a67254705454a250a2a0425042653285a07540324087a953b7a28672b542a58294b24365a254a250a2a792b3426342a042b4807540824072403240b097a286b2a542a58294908454a250a28062b052a28642a58294a094904250428240a286928642a58240a28680628240532080a6a064806250626320
private theorem box8291_11_gram20_checked : box8291_11_gram20.checkToFrom row8291Orientation.signs (fun _ => false) box8291_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box8291_11_gram20_run (by decide +kernel)

def box8291_11_gram18 : Tree 12 := .split 11 0x8240806282408062824072307043a041804132404310 0 6 (148636230956848) box8291_11_gram19 box8291_11_gram20
private theorem box8291_11_gram18_checked : box8291_11_gram18.checkToFrom row8291Orientation.signs (fun _ => false) box8291_11_gram17_left = true :=
  Tree.checkToFrom_split_eq box8291_11_gram18_run box8291_11_gram18_left_eq box8291_11_gram18_right_eq box8291_11_gram19_checked box8291_11_gram20_checked

private def box8291_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_11_gram17_right.bind (run row8291Orientation.signs 32 0x50a885b7a094507454a28062506290427540824087a965a885b7a79280625062754065a885b7a286507454a27540824087a9a286507454a2a792806282407240723080a6a2868294a064704380628291926121404310))).map Grid.toRows)
private def box8291_11_gram21_run0 : Option (Grid 12) := box8291_11_gram21_run0Rows.map Grid.ofRows
private theorem box8291_11_gram21_run0_eq : (box8291_11_gram17_right.bind (run row8291Orientation.signs 32 0x50a885b7a094507454a28062506290427540824087a965a885b7a79280625062754065a885b7a286507454a27540824087a9a286507454a2a792806282407240723080a6a2868294a064704380628291926121404310)) = box8291_11_gram21_run0 := by decide +kernel

private def box8291_11_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_11_gram21_run0.bind (run row8291Orientation.signs 11 0x50a885b7a094507454a28062506290427540824087a9))).map Grid.toRows)
private def box8291_11_gram21_run32 : Option (Grid 12) := box8291_11_gram21_run32Rows.map Grid.ofRows
private theorem box8291_11_gram21_run32_eq : (box8291_11_gram21_run0.bind (run row8291Orientation.signs 11 0x50a885b7a094507454a28062506290427540824087a9)) = box8291_11_gram21_run32 := by decide +kernel

private theorem box8291_11_gram21_run : box8291_11_gram17_right.bind (run row8291Orientation.signs 43 0x50a885b7a094507454a28062506290427540824087a965a885b7a79280625062754065a885b7a286507454a27540824087a9a286507454a2a792806282407240723080a6a2868294a064704380628291926121404310) = box8291_11_gram21_run32 :=
  run_from_eq row8291Orientation.signs 32 11 0x50a885b7a094507454a28062506290427540824087a965a885b7a79280625062754065a885b7a286507454a27540824087a9a286507454a2a792806282407240723080a6a2868294a064704380628291926121404310 box8291_11_gram21_run0_eq (box8291_11_gram21_run32_eq)

def box8291_11_gram21 : Tree 12 := .close 43 0x50a885b7a094507454a28062506290427540824087a965a885b7a79280625062754065a885b7a286507454a27540824087a9a286507454a2a792806282407240723080a6a2868294a064704380628291926121404310
private theorem box8291_11_gram21_checked : box8291_11_gram21.checkToFrom row8291Orientation.signs (fun _ => false) box8291_11_gram17_right = true :=
  Tree.checkToFrom_close_eq box8291_11_gram21_run (by decide +kernel)

def box8291_11_gram17 : Tree 12 := .split 3 0x80a6a0645062 0 4 (38447140105879) box8291_11_gram18 box8291_11_gram21
private theorem box8291_11_gram17_checked : box8291_11_gram17.checkToFrom row8291Orientation.signs (fun _ => false) box8291_11_gram13_right = true :=
  Tree.checkToFrom_split_eq box8291_11_gram17_run box8291_11_gram17_left_eq box8291_11_gram17_right_eq box8291_11_gram18_checked box8291_11_gram21_checked

def box8291_11_gram13 : Tree 12 := .split 1 0x9041 0 6 (137441661815780) box8291_11_gram14 box8291_11_gram17
private theorem box8291_11_gram13_checked : box8291_11_gram13.checkToFrom row8291Orientation.signs (fun _ => false) box8291_11_gram12_left = true :=
  Tree.checkToFrom_split_eq box8291_11_gram13_run box8291_11_gram13_left_eq box8291_11_gram13_right_eq box8291_11_gram14_checked box8291_11_gram17_checked

private def box8291_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_11_gram12_right.bind (run row8291Orientation.signs 32 0x87a9829642a58294a7928062926172402140a28642a58296a28692612140829642a592612140a28642a58296a2869261214042a572308296a286829470439261804121404310))).map Grid.toRows)
private def box8291_11_gram22_run0 : Option (Grid 12) := box8291_11_gram22_run0Rows.map Grid.ofRows
private theorem box8291_11_gram22_run0_eq : (box8291_11_gram12_right.bind (run row8291Orientation.signs 32 0x87a9829642a58294a7928062926172402140a28642a58296a28692612140829642a592612140a28642a58296a2869261214042a572308296a286829470439261804121404310)) = box8291_11_gram22_run0 := by decide +kernel

private def box8291_11_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_11_gram22_run0.bind (run row8291Orientation.signs 3 0x87a9829642a5))).map Grid.toRows)
private def box8291_11_gram22_run32 : Option (Grid 12) := box8291_11_gram22_run32Rows.map Grid.ofRows
private theorem box8291_11_gram22_run32_eq : (box8291_11_gram22_run0.bind (run row8291Orientation.signs 3 0x87a9829642a5)) = box8291_11_gram22_run32 := by decide +kernel

private theorem box8291_11_gram22_run : box8291_11_gram12_right.bind (run row8291Orientation.signs 35 0x87a9829642a58294a7928062926172402140a28642a58296a28692612140829642a592612140a28642a58296a2869261214042a572308296a286829470439261804121404310) = box8291_11_gram22_run32 :=
  run_from_eq row8291Orientation.signs 32 3 0x87a9829642a58294a7928062926172402140a28642a58296a28692612140829642a592612140a28642a58296a2869261214042a572308296a286829470439261804121404310 box8291_11_gram22_run0_eq (box8291_11_gram22_run32_eq)

private def box8291_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_11_gram22_run32 0 0 0 6 (137441661815780) false).map Grid.toRows)
private def box8291_11_gram22_left : Option (Grid 12) := box8291_11_gram22_leftRows.map Grid.ofRows
private theorem box8291_11_gram22_left_eq : splitChild? row8291Orientation.signs box8291_11_gram22_run32 0 0 0 6 (137441661815780) false = box8291_11_gram22_left := by decide +kernel

private def box8291_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_11_gram22_run32 0 0 0 6 (137441661815780) true).map Grid.toRows)
private def box8291_11_gram22_right : Option (Grid 12) := box8291_11_gram22_rightRows.map Grid.ofRows
private theorem box8291_11_gram22_right_eq : splitChild? row8291Orientation.signs box8291_11_gram22_run32 0 0 0 6 (137441661815780) true = box8291_11_gram22_right := by decide +kernel

private def box8291_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_11_gram22_left.bind (run row8291Orientation.signs 23 0x87a9a09842a5a28654a250a28296904292612140a09842a5a2868296a7928062904292617240214042a58294a286))).map Grid.toRows)
private def box8291_11_gram23_run0 : Option (Grid 12) := box8291_11_gram23_run0Rows.map Grid.ofRows
private theorem box8291_11_gram23_run0_eq : (box8291_11_gram22_left.bind (run row8291Orientation.signs 23 0x87a9a09842a5a28654a250a28296904292612140a09842a5a2868296a7928062904292617240214042a58294a286)) = box8291_11_gram23_run0 := by decide +kernel

private theorem box8291_11_gram23_run : box8291_11_gram22_left.bind (run row8291Orientation.signs 23 0x87a9a09842a5a28654a250a28296904292612140a09842a5a2868296a7928062904292617240214042a58294a286) = box8291_11_gram23_run0 :=
  box8291_11_gram23_run0_eq

private def box8291_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_11_gram23_run0 0 0 0 4 (64349479507443) false).map Grid.toRows)
private def box8291_11_gram23_left : Option (Grid 12) := box8291_11_gram23_leftRows.map Grid.ofRows
private theorem box8291_11_gram23_left_eq : splitChild? row8291Orientation.signs box8291_11_gram23_run0 0 0 0 4 (64349479507443) false = box8291_11_gram23_left := by decide +kernel

private def box8291_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_11_gram23_run0 0 0 0 4 (64349479507443) true).map Grid.toRows)
private def box8291_11_gram23_right : Option (Grid 12) := box8291_11_gram23_rightRows.map Grid.ofRows
private theorem box8291_11_gram23_right_eq : splitChild? row8291Orientation.signs box8291_11_gram23_run0 0 0 0 4 (64349479507443) true = box8291_11_gram23_right := by decide +kernel

private def box8291_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_11_gram23_left.bind (run row8291Orientation.signs 28 0x50a885b75062a052754087a974b865a885b7507454a250a2a780754087a9a2868294a09450747043a7929042926180417540724021404310))).map Grid.toRows)
private def box8291_11_gram24_run0 : Option (Grid 12) := box8291_11_gram24_run0Rows.map Grid.ofRows
private theorem box8291_11_gram24_run0_eq : (box8291_11_gram23_left.bind (run row8291Orientation.signs 28 0x50a885b75062a052754087a974b865a885b7507454a250a2a780754087a9a2868294a09450747043a7929042926180417540724021404310)) = box8291_11_gram24_run0 := by decide +kernel

private theorem box8291_11_gram24_run : box8291_11_gram23_left.bind (run row8291Orientation.signs 28 0x50a885b75062a052754087a974b865a885b7507454a250a2a780754087a9a2868294a09450747043a7929042926180417540724021404310) = box8291_11_gram24_run0 :=
  box8291_11_gram24_run0_eq

def box8291_11_gram24 : Tree 12 := .close 28 0x50a885b75062a052754087a974b865a885b7507454a250a2a780754087a9a2868294a09450747043a7929042926180417540724021404310
private theorem box8291_11_gram24_checked : box8291_11_gram24.checkToFrom row8291Orientation.signs (fun _ => false) box8291_11_gram23_left = true :=
  Tree.checkToFrom_close_eq box8291_11_gram24_run (by decide +kernel)

private def box8291_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_11_gram23_right.bind (run row8291Orientation.signs 32 0x652065a850a8a09885b780b750a2b052904292617540214087a9b097a286b2a542a55074b24354a250a2a792b3427540b3878296a2868294a0945074b2437243704354a250a290429261a041804175408340324021404310))).map Grid.toRows)
private def box8291_11_gram25_run0 : Option (Grid 12) := box8291_11_gram25_run0Rows.map Grid.ofRows
private theorem box8291_11_gram25_run0_eq : (box8291_11_gram23_right.bind (run row8291Orientation.signs 32 0x652065a850a8a09885b780b750a2b052904292617540214087a9b097a286b2a542a55074b24354a250a2a792b3427540b3878296a2868294a0945074b2437243704354a250a290429261a041804175408340324021404310)) = box8291_11_gram25_run0 := by decide +kernel

private def box8291_11_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_11_gram25_run0.bind (run row8291Orientation.signs 12 0x652065a850a8a09885b780b750a2b0529042926175402140))).map Grid.toRows)
private def box8291_11_gram25_run32 : Option (Grid 12) := box8291_11_gram25_run32Rows.map Grid.ofRows
private theorem box8291_11_gram25_run32_eq : (box8291_11_gram25_run0.bind (run row8291Orientation.signs 12 0x652065a850a8a09885b780b750a2b0529042926175402140)) = box8291_11_gram25_run32 := by decide +kernel

private theorem box8291_11_gram25_run : box8291_11_gram23_right.bind (run row8291Orientation.signs 44 0x652065a850a8a09885b780b750a2b052904292617540214087a9b097a286b2a542a55074b24354a250a2a792b3427540b3878296a2868294a0945074b2437243704354a250a290429261a041804175408340324021404310) = box8291_11_gram25_run32 :=
  run_from_eq row8291Orientation.signs 32 12 0x652065a850a8a09885b780b750a2b052904292617540214087a9b097a286b2a542a55074b24354a250a2a792b3427540b3878296a2868294a0945074b2437243704354a250a290429261a041804175408340324021404310 box8291_11_gram25_run0_eq (box8291_11_gram25_run32_eq)

def box8291_11_gram25 : Tree 12 := .close 44 0x652065a850a8a09885b780b750a2b052904292617540214087a9b097a286b2a542a55074b24354a250a2a792b3427540b3878296a2868294a0945074b2437243704354a250a290429261a041804175408340324021404310
private theorem box8291_11_gram25_checked : box8291_11_gram25.checkToFrom row8291Orientation.signs (fun _ => false) box8291_11_gram23_right = true :=
  Tree.checkToFrom_close_eq box8291_11_gram25_run (by decide +kernel)

def box8291_11_gram23 : Tree 12 := .split 23 0x87a9a09842a5a28654a250a28296904292612140a09842a5a2868296a7928062904292617240214042a58294a286 0 4 (64349479507443) box8291_11_gram24 box8291_11_gram25
private theorem box8291_11_gram23_checked : box8291_11_gram23.checkToFrom row8291Orientation.signs (fun _ => false) box8291_11_gram22_left = true :=
  Tree.checkToFrom_split_eq box8291_11_gram23_run box8291_11_gram23_left_eq box8291_11_gram23_right_eq box8291_11_gram24_checked box8291_11_gram25_checked

private def box8291_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_11_gram22_right.bind (run row8291Orientation.signs 32 0x543054a995a850a885b753b7b387a08695a4507454a280625062b34285a082909580b4807540324087a965a885b7a2869286b2a542a582945074b24354a250a28062b05285a08290a780754087a9b38783a6a2869286a08642a590845074b24354a250a280628290a7807540a34087a9b097b987b38783a680a6a286a08690a482945074a364a06454a2a792906280625062926183406340724032402140))).map Grid.toRows)
private def box8291_11_gram26_run0 : Option (Grid 12) := box8291_11_gram26_run0Rows.map Grid.ofRows
private theorem box8291_11_gram26_run0_eq : (box8291_11_gram22_right.bind (run row8291Orientation.signs 32 0x543054a995a850a885b753b7b387a08695a4507454a280625062b34285a082909580b4807540324087a965a885b7a2869286b2a542a582945074b24354a250a28062b05285a08290a780754087a9b38783a6a2869286a08642a590845074b24354a250a280628290a7807540a34087a9b097b987b38783a680a6a286a08690a482945074a364a06454a2a792906280625062926183406340724032402140)) = box8291_11_gram26_run0 := by decide +kernel

private def box8291_11_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_11_gram26_run0.bind (run row8291Orientation.signs 32 0x543054a995a850a885b753b7b387a08695a4507454a280625062b34285a082909580b4807540324087a965a885b7a2869286b2a542a582945074b24354a250a28062b05285a08290a780754087a9b38783a6a2869286a08642a590845074))).map Grid.toRows)
private def box8291_11_gram26_run32 : Option (Grid 12) := box8291_11_gram26_run32Rows.map Grid.ofRows
private theorem box8291_11_gram26_run32_eq : (box8291_11_gram26_run0.bind (run row8291Orientation.signs 32 0x543054a995a850a885b753b7b387a08695a4507454a280625062b34285a082909580b4807540324087a965a885b7a2869286b2a542a582945074b24354a250a28062b05285a08290a780754087a9b38783a6a2869286a08642a590845074)) = box8291_11_gram26_run32 := by decide +kernel

private def box8291_11_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_11_gram26_run32.bind (run row8291Orientation.signs 15 0x543054a995a850a885b753b7b387a08695a4507454a280625062b34285a0))).map Grid.toRows)
private def box8291_11_gram26_run64 : Option (Grid 12) := box8291_11_gram26_run64Rows.map Grid.ofRows
private theorem box8291_11_gram26_run64_eq : (box8291_11_gram26_run32.bind (run row8291Orientation.signs 15 0x543054a995a850a885b753b7b387a08695a4507454a280625062b34285a0)) = box8291_11_gram26_run64 := by decide +kernel

private theorem box8291_11_gram26_run : box8291_11_gram22_right.bind (run row8291Orientation.signs 79 0x543054a995a850a885b753b7b387a08695a4507454a280625062b34285a082909580b4807540324087a965a885b7a2869286b2a542a582945074b24354a250a28062b05285a08290a780754087a9b38783a6a2869286a08642a590845074b24354a250a280628290a7807540a34087a9b097b987b38783a680a6a286a08690a482945074a364a06454a2a792906280625062926183406340724032402140) = box8291_11_gram26_run64 :=
  run_from_eq row8291Orientation.signs 32 47 0x543054a995a850a885b753b7b387a08695a4507454a280625062b34285a082909580b4807540324087a965a885b7a2869286b2a542a582945074b24354a250a28062b05285a08290a780754087a9b38783a6a2869286a08642a590845074b24354a250a280628290a7807540a34087a9b097b987b38783a680a6a286a08690a482945074a364a06454a2a792906280625062926183406340724032402140 box8291_11_gram26_run0_eq (run_from_eq row8291Orientation.signs 32 15 0x543054a995a850a885b753b7b387a08695a4507454a280625062b34285a082909580b4807540324087a965a885b7a2869286b2a542a582945074b24354a250a28062b05285a08290a780754087a9b38783a6a2869286a08642a590845074 box8291_11_gram26_run32_eq (box8291_11_gram26_run64_eq))

def box8291_11_gram26 : Tree 12 := .close 79 0x543054a995a850a885b753b7b387a08695a4507454a280625062b34285a082909580b4807540324087a965a885b7a2869286b2a542a582945074b24354a250a28062b05285a08290a780754087a9b38783a6a2869286a08642a590845074b24354a250a280628290a7807540a34087a9b097b987b38783a680a6a286a08690a482945074a364a06454a2a792906280625062926183406340724032402140
private theorem box8291_11_gram26_checked : box8291_11_gram26.checkToFrom row8291Orientation.signs (fun _ => false) box8291_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box8291_11_gram26_run (by decide +kernel)

def box8291_11_gram22 : Tree 12 := .split 35 0x87a9829642a58294a7928062926172402140a28642a58296a28692612140829642a592612140a28642a58296a2869261214042a572308296a286829470439261804121404310 0 6 (137441661815780) box8291_11_gram23 box8291_11_gram26
private theorem box8291_11_gram22_checked : box8291_11_gram22.checkToFrom row8291Orientation.signs (fun _ => false) box8291_11_gram12_right = true :=
  Tree.checkToFrom_split_eq box8291_11_gram22_run box8291_11_gram22_left_eq box8291_11_gram22_right_eq box8291_11_gram23_checked box8291_11_gram26_checked

def box8291_11_gram12 : Tree 12 := .split 1 0x9062 0 4 (51398309806661) box8291_11_gram13 box8291_11_gram22
private theorem box8291_11_gram12_checked : box8291_11_gram12.checkToFrom row8291Orientation.signs (fun _ => false) box8291_11_gram11_left = true :=
  Tree.checkToFrom_split_eq box8291_11_gram12_run box8291_11_gram12_left_eq box8291_11_gram12_right_eq box8291_11_gram13_checked box8291_11_gram22_checked

private def box8291_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_11_gram11_right.bind (run row8291Orientation.signs 32 0xa540542042a540a550a454a250a24062a042a286428642a5826440628290a28642a58294806260428290a28642a582948094a28642a590628290a286928680949062829092869084906282a09260a240a09880a6409690a48094a0649062))).map Grid.toRows)
private def box8291_11_gram27_run0 : Option (Grid 12) := box8291_11_gram27_run0Rows.map Grid.ofRows
private theorem box8291_11_gram27_run0_eq : (box8291_11_gram11_right.bind (run row8291Orientation.signs 32 0xa540542042a540a550a454a250a24062a042a286428642a5826440628290a28642a58294806260428290a28642a582948094a28642a590628290a286928680949062829092869084906282a09260a240a09880a6409690a48094a0649062)) = box8291_11_gram27_run0 := by decide +kernel

private def box8291_11_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_11_gram27_run0.bind (run row8291Orientation.signs 15 0xa540542042a540a550a454a250a24062a042a286428642a5826440628290))).map Grid.toRows)
private def box8291_11_gram27_run32 : Option (Grid 12) := box8291_11_gram27_run32Rows.map Grid.ofRows
private theorem box8291_11_gram27_run32_eq : (box8291_11_gram27_run0.bind (run row8291Orientation.signs 15 0xa540542042a540a550a454a250a24062a042a286428642a5826440628290)) = box8291_11_gram27_run32 := by decide +kernel

private theorem box8291_11_gram27_run : box8291_11_gram11_right.bind (run row8291Orientation.signs 47 0xa540542042a540a550a454a250a24062a042a286428642a5826440628290a28642a58294806260428290a28642a582948094a28642a590628290a286928680949062829092869084906282a09260a240a09880a6409690a48094a0649062) = box8291_11_gram27_run32 :=
  run_from_eq row8291Orientation.signs 32 15 0xa540542042a540a550a454a250a24062a042a286428642a5826440628290a28642a58294806260428290a28642a582948094a28642a590628290a286928680949062829092869084906282a09260a240a09880a6409690a48094a0649062 box8291_11_gram27_run0_eq (box8291_11_gram27_run32_eq)

def box8291_11_gram27 : Tree 12 := .close 47 0xa540542042a540a550a454a250a24062a042a286428642a5826440628290a28642a58294806260428290a28642a582948094a28642a590628290a286928680949062829092869084906282a09260a240a09880a6409690a48094a0649062
private theorem box8291_11_gram27_checked : box8291_11_gram27.checkToFrom row8291Orientation.signs (fun _ => false) box8291_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box8291_11_gram27_run (by decide +kernel)

def box8291_11_gram11 : Tree 12 := .split 0 0x0 0 6 (159830800097917) box8291_11_gram12 box8291_11_gram27
private theorem box8291_11_gram11_checked : box8291_11_gram11.checkToFrom row8291Orientation.signs (fun _ => false) box8291_11_gram10_left = true :=
  Tree.checkToFrom_split_eq box8291_11_gram11_run box8291_11_gram11_left_eq box8291_11_gram11_right_eq box8291_11_gram12_checked box8291_11_gram27_checked

private def box8291_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_11_gram10_right.bind (run row8291Orientation.signs 28 0x42a5a2868296926140312140431042a540314310a286403182904310926121404031431090844031431080a6809490626042a04140314310))).map Grid.toRows)
private def box8291_11_gram28_run0 : Option (Grid 12) := box8291_11_gram28_run0Rows.map Grid.ofRows
private theorem box8291_11_gram28_run0_eq : (box8291_11_gram10_right.bind (run row8291Orientation.signs 28 0x42a5a2868296926140312140431042a540314310a286403182904310926121404031431090844031431080a6809490626042a04140314310)) = box8291_11_gram28_run0 := by decide +kernel

private theorem box8291_11_gram28_run : box8291_11_gram10_right.bind (run row8291Orientation.signs 28 0x42a5a2868296926140312140431042a540314310a286403182904310926121404031431090844031431080a6809490626042a04140314310) = box8291_11_gram28_run0 :=
  box8291_11_gram28_run0_eq

private def box8291_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_11_gram28_run0 0 0 0 6 (136968518127043) false).map Grid.toRows)
private def box8291_11_gram28_left : Option (Grid 12) := box8291_11_gram28_leftRows.map Grid.ofRows
private theorem box8291_11_gram28_left_eq : splitChild? row8291Orientation.signs box8291_11_gram28_run0 0 0 0 6 (136968518127043) false = box8291_11_gram28_left := by decide +kernel

private def box8291_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_11_gram28_run0 0 0 0 6 (136968518127043) true).map Grid.toRows)
private def box8291_11_gram28_right : Option (Grid 12) := box8291_11_gram28_rightRows.map Grid.ofRows
private theorem box8291_11_gram28_right_eq : splitChild? row8291Orientation.signs box8291_11_gram28_run0 0 0 0 6 (136968518127043) true = box8291_11_gram28_right := by decide +kernel

private def box8291_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_11_gram28_left.bind (run row8291Orientation.signs 32 0xb38783a6a28642a5829454a250a287908340a310a286a08642a5806250428296a286829492612140829642a592612140a28642a58296a28692612140829642a592612140a28642a58296a28682949261214042a5a286704340316340431082969261403121404310))).map Grid.toRows)
private def box8291_11_gram29_run0 : Option (Grid 12) := box8291_11_gram29_run0Rows.map Grid.ofRows
private theorem box8291_11_gram29_run0_eq : (box8291_11_gram28_left.bind (run row8291Orientation.signs 32 0xb38783a6a28642a5829454a250a287908340a310a286a08642a5806250428296a286829492612140829642a592612140a28642a58296a28692612140829642a592612140a28642a58296a28682949261214042a5a286704340316340431082969261403121404310)) = box8291_11_gram29_run0 := by decide +kernel

private def box8291_11_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_11_gram29_run0.bind (run row8291Orientation.signs 20 0xb38783a6a28642a5829454a250a287908340a310a286a08642a5806250428296a286829492612140))).map Grid.toRows)
private def box8291_11_gram29_run32 : Option (Grid 12) := box8291_11_gram29_run32Rows.map Grid.ofRows
private theorem box8291_11_gram29_run32_eq : (box8291_11_gram29_run0.bind (run row8291Orientation.signs 20 0xb38783a6a28642a5829454a250a287908340a310a286a08642a5806250428296a286829492612140)) = box8291_11_gram29_run32 := by decide +kernel

private theorem box8291_11_gram29_run : box8291_11_gram28_left.bind (run row8291Orientation.signs 52 0xb38783a6a28642a5829454a250a287908340a310a286a08642a5806250428296a286829492612140829642a592612140a28642a58296a28692612140829642a592612140a28642a58296a28682949261214042a5a286704340316340431082969261403121404310) = box8291_11_gram29_run32 :=
  run_from_eq row8291Orientation.signs 32 20 0xb38783a6a28642a5829454a250a287908340a310a286a08642a5806250428296a286829492612140829642a592612140a28642a58296a28692612140829642a592612140a28642a58296a28682949261214042a5a286704340316340431082969261403121404310 box8291_11_gram29_run0_eq (box8291_11_gram29_run32_eq)

private def box8291_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_11_gram29_run32 0 0 0 4 (95400205655458) false).map Grid.toRows)
private def box8291_11_gram29_left : Option (Grid 12) := box8291_11_gram29_leftRows.map Grid.ofRows
private theorem box8291_11_gram29_left_eq : splitChild? row8291Orientation.signs box8291_11_gram29_run32 0 0 0 4 (95400205655458) false = box8291_11_gram29_left := by decide +kernel

private def box8291_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_11_gram29_run32 0 0 0 4 (95400205655458) true).map Grid.toRows)
private def box8291_11_gram29_right : Option (Grid 12) := box8291_11_gram29_rightRows.map Grid.ofRows
private theorem box8291_11_gram29_right_eq : splitChild? row8291Orientation.signs box8291_11_gram29_run32 0 0 0 4 (95400205655458) true = box8291_11_gram29_right := by decide +kernel

private def box8291_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_11_gram29_left.bind (run row8291Orientation.signs 32 0x72b5b2a5b2437243b342ba8075403240b487b387b087a286a08672b5b2a542a55074b073b24354a250a28062b05287908340b38783a68296a286a086829490845074b243704354a250a28062829192618041754083406340324021404310))).map Grid.toRows)
private def box8291_11_gram30_run0 : Option (Grid 12) := box8291_11_gram30_run0Rows.map Grid.ofRows
private theorem box8291_11_gram30_run0_eq : (box8291_11_gram29_left.bind (run row8291Orientation.signs 32 0x72b5b2a5b2437243b342ba8075403240b487b387b087a286a08672b5b2a542a55074b073b24354a250a28062b05287908340b38783a68296a286a086829490845074b243704354a250a28062829192618041754083406340324021404310)) = box8291_11_gram30_run0 := by decide +kernel

private def box8291_11_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_11_gram30_run0.bind (run row8291Orientation.signs 15 0x72b5b2a5b2437243b342ba8075403240b487b387b087a286a08672b5b2a5))).map Grid.toRows)
private def box8291_11_gram30_run32 : Option (Grid 12) := box8291_11_gram30_run32Rows.map Grid.ofRows
private theorem box8291_11_gram30_run32_eq : (box8291_11_gram30_run0.bind (run row8291Orientation.signs 15 0x72b5b2a5b2437243b342ba8075403240b487b387b087a286a08672b5b2a5)) = box8291_11_gram30_run32 := by decide +kernel

private theorem box8291_11_gram30_run : box8291_11_gram29_left.bind (run row8291Orientation.signs 47 0x72b5b2a5b2437243b342ba8075403240b487b387b087a286a08672b5b2a542a55074b073b24354a250a28062b05287908340b38783a68296a286a086829490845074b243704354a250a28062829192618041754083406340324021404310) = box8291_11_gram30_run32 :=
  run_from_eq row8291Orientation.signs 32 15 0x72b5b2a5b2437243b342ba8075403240b487b387b087a286a08672b5b2a542a55074b073b24354a250a28062b05287908340b38783a68296a286a086829490845074b243704354a250a28062829192618041754083406340324021404310 box8291_11_gram30_run0_eq (box8291_11_gram30_run32_eq)

def box8291_11_gram30 : Tree 12 := .close 47 0x72b5b2a5b2437243b342ba8075403240b487b387b087a286a08672b5b2a542a55074b073b24354a250a28062b05287908340b38783a68296a286a086829490845074b243704354a250a28062829192618041754083406340324021404310
private theorem box8291_11_gram30_checked : box8291_11_gram30.checkToFrom row8291Orientation.signs (fun _ => false) box8291_11_gram29_left = true :=
  Tree.checkToFrom_close_eq box8291_11_gram30_run (by decide +kernel)

private def box8291_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_11_gram29_right.bind (run row8291Orientation.signs 1 0x6140))).map Grid.toRows)
private def box8291_11_gram31_run0 : Option (Grid 12) := box8291_11_gram31_run0Rows.map Grid.ofRows
private theorem box8291_11_gram31_run0_eq : (box8291_11_gram29_right.bind (run row8291Orientation.signs 1 0x6140)) = box8291_11_gram31_run0 := by decide +kernel

private theorem box8291_11_gram31_run : box8291_11_gram29_right.bind (run row8291Orientation.signs 1 0x6140) = box8291_11_gram31_run0 :=
  box8291_11_gram31_run0_eq

def box8291_11_gram31 : Tree 12 := .close 1 0x6140
private theorem box8291_11_gram31_checked : box8291_11_gram31.checkToFrom row8291Orientation.signs (fun _ => false) box8291_11_gram29_right = true :=
  Tree.checkToFrom_close_eq box8291_11_gram31_run (by decide +kernel)

def box8291_11_gram29 : Tree 12 := .split 52 0xb38783a6a28642a5829454a250a287908340a310a286a08642a5806250428296a286829492612140829642a592612140a28642a58296a28692612140829642a592612140a28642a58296a28682949261214042a5a286704340316340431082969261403121404310 0 4 (95400205655458) box8291_11_gram30 box8291_11_gram31
private theorem box8291_11_gram29_checked : box8291_11_gram29.checkToFrom row8291Orientation.signs (fun _ => false) box8291_11_gram28_left = true :=
  Tree.checkToFrom_split_eq box8291_11_gram29_run box8291_11_gram29_left_eq box8291_11_gram29_right_eq box8291_11_gram30_checked box8291_11_gram31_checked

private def box8291_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_11_gram28_right.bind (run row8291Orientation.signs 1 0x6140))).map Grid.toRows)
private def box8291_11_gram32_run0 : Option (Grid 12) := box8291_11_gram32_run0Rows.map Grid.ofRows
private theorem box8291_11_gram32_run0_eq : (box8291_11_gram28_right.bind (run row8291Orientation.signs 1 0x6140)) = box8291_11_gram32_run0 := by decide +kernel

private theorem box8291_11_gram32_run : box8291_11_gram28_right.bind (run row8291Orientation.signs 1 0x6140) = box8291_11_gram32_run0 :=
  box8291_11_gram32_run0_eq

def box8291_11_gram32 : Tree 12 := .close 1 0x6140
private theorem box8291_11_gram32_checked : box8291_11_gram32.checkToFrom row8291Orientation.signs (fun _ => false) box8291_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box8291_11_gram32_run (by decide +kernel)

def box8291_11_gram28 : Tree 12 := .split 28 0x42a5a2868296926140312140431042a540314310a286403182904310926121404031431090844031431080a6809490626042a04140314310 0 6 (136968518127043) box8291_11_gram29 box8291_11_gram32
private theorem box8291_11_gram28_checked : box8291_11_gram28.checkToFrom row8291Orientation.signs (fun _ => false) box8291_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box8291_11_gram28_run box8291_11_gram28_left_eq box8291_11_gram28_right_eq box8291_11_gram29_checked box8291_11_gram32_checked

def box8291_11_gram10 : Tree 12 := .split 0 0x0 0 4 (77300649208225) box8291_11_gram11 box8291_11_gram28
theorem box8291_11_gram10_checked : box8291_11_gram10.checkToFrom row8291Orientation.signs (fun _ => false) box8291_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box8291_11_gram10_run box8291_11_gram10_left_eq box8291_11_gram10_right_eq box8291_11_gram11_checked box8291_11_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
