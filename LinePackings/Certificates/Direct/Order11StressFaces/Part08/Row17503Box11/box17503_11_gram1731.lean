module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_11_gram1731_run : box17503_11_gram1699_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1699_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1699_right

private def box17503_11_gram1731_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1699_right 0 0 1 8 (126722505192529) false).map Grid.toRows)
private def box17503_11_gram1731_left : Option (Grid 11) := box17503_11_gram1731_leftRows.map Grid.ofRows
private theorem box17503_11_gram1731_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1699_right 0 0 1 8 (126722505192529) false = box17503_11_gram1731_left := by decide +kernel

private def box17503_11_gram1731_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1699_right 0 0 1 8 (126722505192529) true).map Grid.toRows)
private def box17503_11_gram1731_right : Option (Grid 11) := box17503_11_gram1731_rightRows.map Grid.ofRows
private theorem box17503_11_gram1731_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1699_right 0 0 1 8 (126722505192529) true = box17503_11_gram1731_right := by decide +kernel

private def box17503_11_gram1732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1731_left.bind (run row17503Orientation.signs 3 0x51a4a0818031))).map Grid.toRows)
private def box17503_11_gram1732_run0 : Option (Grid 11) := box17503_11_gram1732_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1732_run0_eq : (box17503_11_gram1731_left.bind (run row17503Orientation.signs 3 0x51a4a0818031)) = box17503_11_gram1732_run0 := by decide +kernel

private theorem box17503_11_gram1732_run : box17503_11_gram1731_left.bind (run row17503Orientation.signs 3 0x51a4a0818031) = box17503_11_gram1732_run0 :=
  box17503_11_gram1732_run0_eq

private def box17503_11_gram1732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1732_run0 0 0 1 10 (161947168607978) false).map Grid.toRows)
private def box17503_11_gram1732_left : Option (Grid 11) := box17503_11_gram1732_leftRows.map Grid.ofRows
private theorem box17503_11_gram1732_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1732_run0 0 0 1 10 (161947168607978) false = box17503_11_gram1732_left := by decide +kernel

private def box17503_11_gram1732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1732_run0 0 0 1 10 (161947168607978) true).map Grid.toRows)
private def box17503_11_gram1732_right : Option (Grid 11) := box17503_11_gram1732_rightRows.map Grid.ofRows
private theorem box17503_11_gram1732_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1732_run0 0 0 1 10 (161947168607978) true = box17503_11_gram1732_right := by decide +kernel

private def box17503_11_gram1733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1732_left.bind (run row17503Orientation.signs 8 0x43104098905292a121a0a920a28521a49582905282a04298a285928582a0a28582a0a9809580a2859081425182a09184908454a14381a251904184a051a850a8918484a140a1a081))).map Grid.toRows)
private def box17503_11_gram1733_run0 : Option (Grid 11) := box17503_11_gram1733_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1733_run0_eq : (box17503_11_gram1732_left.bind (run row17503Orientation.signs 8 0x43104098905292a121a0a920a28521a49582905282a04298a285928582a0a28582a0a9809580a2859081425182a09184908454a14381a251904184a051a850a8918484a140a1a081)) = box17503_11_gram1733_run0 := by decide +kernel

private def box17503_11_gram1733_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1733_run0.bind (run row17503Orientation.signs 8 0x43104098905292a121a0a920a28521a49582905282a04298a285928582a0a28582a0a9809580a2859081425182a09184908454a14381a251))).map Grid.toRows)
private def box17503_11_gram1733_run8 : Option (Grid 11) := box17503_11_gram1733_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1733_run8_eq : (box17503_11_gram1733_run0.bind (run row17503Orientation.signs 8 0x43104098905292a121a0a920a28521a49582905282a04298a285928582a0a28582a0a9809580a2859081425182a09184908454a14381a251)) = box17503_11_gram1733_run8 := by decide +kernel

private def box17503_11_gram1733_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1733_run8.bind (run row17503Orientation.signs 8 0x43104098905292a121a0a920a28521a49582905282a04298a285928582a0a28582a0a9809580a285))).map Grid.toRows)
private def box17503_11_gram1733_run16 : Option (Grid 11) := box17503_11_gram1733_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1733_run16_eq : (box17503_11_gram1733_run8.bind (run row17503Orientation.signs 8 0x43104098905292a121a0a920a28521a49582905282a04298a285928582a0a28582a0a9809580a285)) = box17503_11_gram1733_run16 := by decide +kernel

private def box17503_11_gram1733_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1733_run16.bind (run row17503Orientation.signs 8 0x43104098905292a121a0a920a28521a49582905282a04298))).map Grid.toRows)
private def box17503_11_gram1733_run24 : Option (Grid 11) := box17503_11_gram1733_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1733_run24_eq : (box17503_11_gram1733_run16.bind (run row17503Orientation.signs 8 0x43104098905292a121a0a920a28521a49582905282a04298)) = box17503_11_gram1733_run24 := by decide +kernel

private def box17503_11_gram1733_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1733_run24.bind (run row17503Orientation.signs 4 0x43104098905292a1))).map Grid.toRows)
private def box17503_11_gram1733_run32 : Option (Grid 11) := box17503_11_gram1733_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1733_run32_eq : (box17503_11_gram1733_run24.bind (run row17503Orientation.signs 4 0x43104098905292a1)) = box17503_11_gram1733_run32 := by decide +kernel

private theorem box17503_11_gram1733_run : box17503_11_gram1732_left.bind (run row17503Orientation.signs 36 0x43104098905292a121a0a920a28521a49582905282a04298a285928582a0a28582a0a9809580a2859081425182a09184908454a14381a251904184a051a850a8918484a140a1a081) = box17503_11_gram1733_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x43104098905292a121a0a920a28521a49582905282a04298a285928582a0a28582a0a9809580a2859081425182a09184908454a14381a251904184a051a850a8918484a140a1a081 box17503_11_gram1733_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x43104098905292a121a0a920a28521a49582905282a04298a285928582a0a28582a0a9809580a2859081425182a09184908454a14381a251 box17503_11_gram1733_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x43104098905292a121a0a920a28521a49582905282a04298a285928582a0a28582a0a9809580a285 box17503_11_gram1733_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x43104098905292a121a0a920a28521a49582905282a04298 box17503_11_gram1733_run24_eq (box17503_11_gram1733_run32_eq))))

def box17503_11_gram1733 : Tree 11 := .close 36 0x43104098905292a121a0a920a28521a49582905282a04298a285928582a0a28582a0a9809580a2859081425182a09184908454a14381a251904184a051a850a8918484a140a1a081
private theorem box17503_11_gram1733_checked : box17503_11_gram1733.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1732_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1733_run (by decide +kernel)

private def box17503_11_gram1734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1732_right.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a285904182a09184a25184a051a851a454a140a1a041))).map Grid.toRows)
private def box17503_11_gram1734_run0 : Option (Grid 11) := box17503_11_gram1734_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1734_run0_eq : (box17503_11_gram1732_right.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a285904182a09184a25184a051a851a454a140a1a041)) = box17503_11_gram1734_run0 := by decide +kernel

private def box17503_11_gram1734_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1734_run0.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a285904182a0))).map Grid.toRows)
private def box17503_11_gram1734_run8 : Option (Grid 11) := box17503_11_gram1734_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1734_run8_eq : (box17503_11_gram1734_run0.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a285904182a0)) = box17503_11_gram1734_run8 := by decide +kernel

private theorem box17503_11_gram1734_run : box17503_11_gram1732_right.bind (run row17503Orientation.signs 16 0x82a0a28582a0a28582a0a285904182a09184a25184a051a851a454a140a1a041) = box17503_11_gram1734_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x82a0a28582a0a28582a0a285904182a09184a25184a051a851a454a140a1a041 box17503_11_gram1734_run0_eq (box17503_11_gram1734_run8_eq)

private def box17503_11_gram1734_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1734_run8 0 0 8 10 (-62136645636466) false).map Grid.toRows)
private def box17503_11_gram1734_left : Option (Grid 11) := box17503_11_gram1734_leftRows.map Grid.ofRows
private theorem box17503_11_gram1734_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1734_run8 0 0 8 10 (-62136645636466) false = box17503_11_gram1734_left := by decide +kernel

private def box17503_11_gram1734_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1734_run8 0 0 8 10 (-62136645636466) true).map Grid.toRows)
private def box17503_11_gram1734_right : Option (Grid 11) := box17503_11_gram1734_rightRows.map Grid.ofRows
private theorem box17503_11_gram1734_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1734_run8 0 0 8 10 (-62136645636466) true = box17503_11_gram1734_right := by decide +kernel

private def box17503_11_gram1735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1734_left.bind (run row17503Orientation.signs 8 0x906292859580605254a1908153a851a850a8a28591849084a38184a0))).map Grid.toRows)
private def box17503_11_gram1735_run0 : Option (Grid 11) := box17503_11_gram1735_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1735_run0_eq : (box17503_11_gram1734_left.bind (run row17503Orientation.signs 8 0x906292859580605254a1908153a851a850a8a28591849084a38184a0)) = box17503_11_gram1735_run0 := by decide +kernel

private def box17503_11_gram1735_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1735_run0.bind (run row17503Orientation.signs 6 0x906292859580605254a19081))).map Grid.toRows)
private def box17503_11_gram1735_run8 : Option (Grid 11) := box17503_11_gram1735_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1735_run8_eq : (box17503_11_gram1735_run0.bind (run row17503Orientation.signs 6 0x906292859580605254a19081)) = box17503_11_gram1735_run8 := by decide +kernel

private theorem box17503_11_gram1735_run : box17503_11_gram1734_left.bind (run row17503Orientation.signs 14 0x906292859580605254a1908153a851a850a8a28591849084a38184a0) = box17503_11_gram1735_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x906292859580605254a1908153a851a850a8a28591849084a38184a0 box17503_11_gram1735_run0_eq (box17503_11_gram1735_run8_eq)

private def box17503_11_gram1735_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1735_run8 0 0 1 8 (114613570270901) false).map Grid.toRows)
private def box17503_11_gram1735_left : Option (Grid 11) := box17503_11_gram1735_leftRows.map Grid.ofRows
private theorem box17503_11_gram1735_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1735_run8 0 0 1 8 (114613570270901) false = box17503_11_gram1735_left := by decide +kernel

private def box17503_11_gram1735_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1735_run8 0 0 1 8 (114613570270901) true).map Grid.toRows)
private def box17503_11_gram1735_right : Option (Grid 11) := box17503_11_gram1735_rightRows.map Grid.ofRows
private theorem box17503_11_gram1735_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1735_run8 0 0 1 8 (114613570270901) true = box17503_11_gram1735_right := by decide +kernel

private def box17503_11_gram1736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1735_left.bind (run row17503Orientation.signs 8 0x908490a2a092905292a1a9819081408184a021a0a92050a892859184954384a193814381a0818031))).map Grid.toRows)
private def box17503_11_gram1736_run0 : Option (Grid 11) := box17503_11_gram1736_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1736_run0_eq : (box17503_11_gram1735_left.bind (run row17503Orientation.signs 8 0x908490a2a092905292a1a9819081408184a021a0a92050a892859184954384a193814381a0818031)) = box17503_11_gram1736_run0 := by decide +kernel

private def box17503_11_gram1736_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1736_run0.bind (run row17503Orientation.signs 8 0x908490a2a092905292a1a9819081408184a021a0a92050a8))).map Grid.toRows)
private def box17503_11_gram1736_run8 : Option (Grid 11) := box17503_11_gram1736_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1736_run8_eq : (box17503_11_gram1736_run0.bind (run row17503Orientation.signs 8 0x908490a2a092905292a1a9819081408184a021a0a92050a8)) = box17503_11_gram1736_run8 := by decide +kernel

private def box17503_11_gram1736_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1736_run8.bind (run row17503Orientation.signs 4 0x908490a2a0929052))).map Grid.toRows)
private def box17503_11_gram1736_run16 : Option (Grid 11) := box17503_11_gram1736_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1736_run16_eq : (box17503_11_gram1736_run8.bind (run row17503Orientation.signs 4 0x908490a2a0929052)) = box17503_11_gram1736_run16 := by decide +kernel

private theorem box17503_11_gram1736_run : box17503_11_gram1735_left.bind (run row17503Orientation.signs 20 0x908490a2a092905292a1a9819081408184a021a0a92050a892859184954384a193814381a0818031) = box17503_11_gram1736_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x908490a2a092905292a1a9819081408184a021a0a92050a892859184954384a193814381a0818031 box17503_11_gram1736_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x908490a2a092905292a1a9819081408184a021a0a92050a8 box17503_11_gram1736_run8_eq (box17503_11_gram1736_run16_eq))

def box17503_11_gram1736 : Tree 11 := .close 20 0x908490a2a092905292a1a9819081408184a021a0a92050a892859184954384a193814381a0818031
private theorem box17503_11_gram1736_checked : box17503_11_gram1736.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1735_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1736_run (by decide +kernel)

private def box17503_11_gram1737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1735_right.bind (run row17503Orientation.signs 8 0xa941a92121a09180a92021a991a4a943905243819081a92092859184954384a1a981a3819381438190818031))).map Grid.toRows)
private def box17503_11_gram1737_run0 : Option (Grid 11) := box17503_11_gram1737_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1737_run0_eq : (box17503_11_gram1735_right.bind (run row17503Orientation.signs 8 0xa941a92121a09180a92021a991a4a943905243819081a92092859184954384a1a981a3819381438190818031)) = box17503_11_gram1737_run0 := by decide +kernel

private def box17503_11_gram1737_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1737_run0.bind (run row17503Orientation.signs 8 0xa941a92121a09180a92021a991a4a943905243819081a92092859184))).map Grid.toRows)
private def box17503_11_gram1737_run8 : Option (Grid 11) := box17503_11_gram1737_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1737_run8_eq : (box17503_11_gram1737_run0.bind (run row17503Orientation.signs 8 0xa941a92121a09180a92021a991a4a943905243819081a92092859184)) = box17503_11_gram1737_run8 := by decide +kernel

private def box17503_11_gram1737_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1737_run8.bind (run row17503Orientation.signs 6 0xa941a92121a09180a92021a9))).map Grid.toRows)
private def box17503_11_gram1737_run16 : Option (Grid 11) := box17503_11_gram1737_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1737_run16_eq : (box17503_11_gram1737_run8.bind (run row17503Orientation.signs 6 0xa941a92121a09180a92021a9)) = box17503_11_gram1737_run16 := by decide +kernel

private theorem box17503_11_gram1737_run : box17503_11_gram1735_right.bind (run row17503Orientation.signs 22 0xa941a92121a09180a92021a991a4a943905243819081a92092859184954384a1a981a3819381438190818031) = box17503_11_gram1737_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa941a92121a09180a92021a991a4a943905243819081a92092859184954384a1a981a3819381438190818031 box17503_11_gram1737_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa941a92121a09180a92021a991a4a943905243819081a92092859184 box17503_11_gram1737_run8_eq (box17503_11_gram1737_run16_eq))

def box17503_11_gram1737 : Tree 11 := .close 22 0xa941a92121a09180a92021a991a4a943905243819081a92092859184954384a1a981a3819381438190818031
private theorem box17503_11_gram1737_checked : box17503_11_gram1737.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1735_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1737_run (by decide +kernel)

def box17503_11_gram1735 : Tree 11 := .split 14 0x906292859580605254a1908153a851a850a8a28591849084a38184a0 1 8 (114613570270901) box17503_11_gram1736 box17503_11_gram1737
private theorem box17503_11_gram1735_checked : box17503_11_gram1735.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1734_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1735_run box17503_11_gram1735_left_eq box17503_11_gram1735_right_eq box17503_11_gram1736_checked box17503_11_gram1737_checked

private def box17503_11_gram1738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1734_right.bind (run row17503Orientation.signs 8 0x8410409890529285954354a19381438184a082a0431053a851a850a8918484a140a1a381a081))).map Grid.toRows)
private def box17503_11_gram1738_run0 : Option (Grid 11) := box17503_11_gram1738_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1738_run0_eq : (box17503_11_gram1734_right.bind (run row17503Orientation.signs 8 0x8410409890529285954354a19381438184a082a0431053a851a850a8918484a140a1a381a081)) = box17503_11_gram1738_run0 := by decide +kernel

private def box17503_11_gram1738_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1738_run0.bind (run row17503Orientation.signs 8 0x8410409890529285954354a19381438184a082a04310))).map Grid.toRows)
private def box17503_11_gram1738_run8 : Option (Grid 11) := box17503_11_gram1738_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1738_run8_eq : (box17503_11_gram1738_run0.bind (run row17503Orientation.signs 8 0x8410409890529285954354a19381438184a082a04310)) = box17503_11_gram1738_run8 := by decide +kernel

private def box17503_11_gram1738_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1738_run8.bind (run row17503Orientation.signs 3 0x841040989052))).map Grid.toRows)
private def box17503_11_gram1738_run16 : Option (Grid 11) := box17503_11_gram1738_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1738_run16_eq : (box17503_11_gram1738_run8.bind (run row17503Orientation.signs 3 0x841040989052)) = box17503_11_gram1738_run16 := by decide +kernel

private theorem box17503_11_gram1738_run : box17503_11_gram1734_right.bind (run row17503Orientation.signs 19 0x8410409890529285954354a19381438184a082a0431053a851a850a8918484a140a1a381a081) = box17503_11_gram1738_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x8410409890529285954354a19381438184a082a0431053a851a850a8918484a140a1a381a081 box17503_11_gram1738_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x8410409890529285954354a19381438184a082a04310 box17503_11_gram1738_run8_eq (box17503_11_gram1738_run16_eq))

def box17503_11_gram1738 : Tree 11 := .close 19 0x8410409890529285954354a19381438184a082a0431053a851a850a8918484a140a1a381a081
private theorem box17503_11_gram1738_checked : box17503_11_gram1738.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1734_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1738_run (by decide +kernel)

def box17503_11_gram1734 : Tree 11 := .split 16 0x82a0a28582a0a28582a0a285904182a09184a25184a051a851a454a140a1a041 8 10 (-62136645636466) box17503_11_gram1735 box17503_11_gram1738
private theorem box17503_11_gram1734_checked : box17503_11_gram1734.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1732_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1734_run box17503_11_gram1734_left_eq box17503_11_gram1734_right_eq box17503_11_gram1735_checked box17503_11_gram1738_checked

def box17503_11_gram1732 : Tree 11 := .split 3 0x51a4a0818031 1 10 (161947168607978) box17503_11_gram1733 box17503_11_gram1734
private theorem box17503_11_gram1732_checked : box17503_11_gram1732.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1731_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1732_run box17503_11_gram1732_left_eq box17503_11_gram1732_right_eq box17503_11_gram1733_checked box17503_11_gram1734_checked

private def box17503_11_gram1739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1731_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_11_gram1739_run0 : Option (Grid 11) := box17503_11_gram1739_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1739_run0_eq : (box17503_11_gram1731_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_11_gram1739_run0 := by decide +kernel

private theorem box17503_11_gram1739_run : box17503_11_gram1731_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_11_gram1739_run0 :=
  box17503_11_gram1739_run0_eq

private def box17503_11_gram1739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1739_run0 0 0 1 10 (161947168607978) false).map Grid.toRows)
private def box17503_11_gram1739_left : Option (Grid 11) := box17503_11_gram1739_leftRows.map Grid.ofRows
private theorem box17503_11_gram1739_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1739_run0 0 0 1 10 (161947168607978) false = box17503_11_gram1739_left := by decide +kernel

private def box17503_11_gram1739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1739_run0 0 0 1 10 (161947168607978) true).map Grid.toRows)
private def box17503_11_gram1739_right : Option (Grid 11) := box17503_11_gram1739_rightRows.map Grid.ofRows
private theorem box17503_11_gram1739_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1739_run0 0 0 1 10 (161947168607978) true = box17503_11_gram1739_right := by decide +kernel

private def box17503_11_gram1740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1739_left.bind (run row17503Orientation.signs 2 0x51a4a081))).map Grid.toRows)
private def box17503_11_gram1740_run0 : Option (Grid 11) := box17503_11_gram1740_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1740_run0_eq : (box17503_11_gram1739_left.bind (run row17503Orientation.signs 2 0x51a4a081)) = box17503_11_gram1740_run0 := by decide +kernel

private theorem box17503_11_gram1740_run : box17503_11_gram1739_left.bind (run row17503Orientation.signs 2 0x51a4a081) = box17503_11_gram1740_run0 :=
  box17503_11_gram1740_run0_eq

private def box17503_11_gram1740_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1740_run0 0 0 8 10 (-62136645636466) false).map Grid.toRows)
private def box17503_11_gram1740_left : Option (Grid 11) := box17503_11_gram1740_leftRows.map Grid.ofRows
private theorem box17503_11_gram1740_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1740_run0 0 0 8 10 (-62136645636466) false = box17503_11_gram1740_left := by decide +kernel

private def box17503_11_gram1740_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1740_run0 0 0 8 10 (-62136645636466) true).map Grid.toRows)
private def box17503_11_gram1740_right : Option (Grid 11) := box17503_11_gram1740_rightRows.map Grid.ofRows
private theorem box17503_11_gram1740_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1740_run0 0 0 8 10 (-62136645636466) true = box17503_11_gram1740_right := by decide +kernel

private def box17503_11_gram1741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1740_left.bind (run row17503Orientation.signs 8 0xa28582a0a285904182a0a28591a482a04081a25151a884a1))).map Grid.toRows)
private def box17503_11_gram1741_run0 : Option (Grid 11) := box17503_11_gram1741_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1741_run0_eq : (box17503_11_gram1740_left.bind (run row17503Orientation.signs 8 0xa28582a0a285904182a0a28591a482a04081a25151a884a1)) = box17503_11_gram1741_run0 := by decide +kernel

private def box17503_11_gram1741_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1741_run0.bind (run row17503Orientation.signs 4 0xa28582a0a2859041))).map Grid.toRows)
private def box17503_11_gram1741_run8 : Option (Grid 11) := box17503_11_gram1741_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1741_run8_eq : (box17503_11_gram1741_run0.bind (run row17503Orientation.signs 4 0xa28582a0a2859041)) = box17503_11_gram1741_run8 := by decide +kernel

private theorem box17503_11_gram1741_run : box17503_11_gram1740_left.bind (run row17503Orientation.signs 12 0xa28582a0a285904182a0a28591a482a04081a25151a884a1) = box17503_11_gram1741_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa28582a0a285904182a0a28591a482a04081a25151a884a1 box17503_11_gram1741_run0_eq (box17503_11_gram1741_run8_eq)

private def box17503_11_gram1741_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1741_run8 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram1741_left : Option (Grid 11) := box17503_11_gram1741_leftRows.map Grid.ofRows
private theorem box17503_11_gram1741_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1741_run8 0 0 1 8 (138831440114157) false = box17503_11_gram1741_left := by decide +kernel

private def box17503_11_gram1741_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1741_run8 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram1741_right : Option (Grid 11) := box17503_11_gram1741_rightRows.map Grid.ofRows
private theorem box17503_11_gram1741_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1741_run8 0 0 1 8 (138831440114157) true = box17503_11_gram1741_right := by decide +kernel

private def box17503_11_gram1742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1741_left.bind (run row17503Orientation.signs 8 0x809490529285954354a14381408182a053a851a850a884a1a3819381a0818031))).map Grid.toRows)
private def box17503_11_gram1742_run0 : Option (Grid 11) := box17503_11_gram1742_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1742_run0_eq : (box17503_11_gram1741_left.bind (run row17503Orientation.signs 8 0x809490529285954354a14381408182a053a851a850a884a1a3819381a0818031)) = box17503_11_gram1742_run0 := by decide +kernel

private def box17503_11_gram1742_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1742_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a14381408182a0))).map Grid.toRows)
private def box17503_11_gram1742_run8 : Option (Grid 11) := box17503_11_gram1742_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1742_run8_eq : (box17503_11_gram1742_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a14381408182a0)) = box17503_11_gram1742_run8 := by decide +kernel

private theorem box17503_11_gram1742_run : box17503_11_gram1741_left.bind (run row17503Orientation.signs 16 0x809490529285954354a14381408182a053a851a850a884a1a3819381a0818031) = box17503_11_gram1742_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x809490529285954354a14381408182a053a851a850a884a1a3819381a0818031 box17503_11_gram1742_run0_eq (box17503_11_gram1742_run8_eq)

def box17503_11_gram1742 : Tree 11 := .close 16 0x809490529285954354a14381408182a053a851a850a884a1a3819381a0818031
private theorem box17503_11_gram1742_checked : box17503_11_gram1742.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1741_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1742_run (by decide +kernel)

private def box17503_11_gram1743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1741_right.bind (run row17503Orientation.signs 8 0x90a29081a941a041a9809180409891a2905221a092a8a2859285a943954354a19381438182a053a891a850a89184908484a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_11_gram1743_run0 : Option (Grid 11) := box17503_11_gram1743_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1743_run0_eq : (box17503_11_gram1741_right.bind (run row17503Orientation.signs 8 0x90a29081a941a041a9809180409891a2905221a092a8a2859285a943954354a19381438182a053a891a850a89184908484a140a1a981a381a0818031)) = box17503_11_gram1743_run0 := by decide +kernel

private def box17503_11_gram1743_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1743_run0.bind (run row17503Orientation.signs 8 0x90a29081a941a041a9809180409891a2905221a092a8a2859285a943954354a19381438182a053a891a850a8))).map Grid.toRows)
private def box17503_11_gram1743_run8 : Option (Grid 11) := box17503_11_gram1743_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1743_run8_eq : (box17503_11_gram1743_run0.bind (run row17503Orientation.signs 8 0x90a29081a941a041a9809180409891a2905221a092a8a2859285a943954354a19381438182a053a891a850a8)) = box17503_11_gram1743_run8 := by decide +kernel

private def box17503_11_gram1743_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1743_run8.bind (run row17503Orientation.signs 8 0x90a29081a941a041a9809180409891a2905221a092a8a2859285a943))).map Grid.toRows)
private def box17503_11_gram1743_run16 : Option (Grid 11) := box17503_11_gram1743_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1743_run16_eq : (box17503_11_gram1743_run8.bind (run row17503Orientation.signs 8 0x90a29081a941a041a9809180409891a2905221a092a8a2859285a943)) = box17503_11_gram1743_run16 := by decide +kernel

private def box17503_11_gram1743_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1743_run16.bind (run row17503Orientation.signs 6 0x90a29081a941a041a9809180))).map Grid.toRows)
private def box17503_11_gram1743_run24 : Option (Grid 11) := box17503_11_gram1743_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1743_run24_eq : (box17503_11_gram1743_run16.bind (run row17503Orientation.signs 6 0x90a29081a941a041a9809180)) = box17503_11_gram1743_run24 := by decide +kernel

private theorem box17503_11_gram1743_run : box17503_11_gram1741_right.bind (run row17503Orientation.signs 30 0x90a29081a941a041a9809180409891a2905221a092a8a2859285a943954354a19381438182a053a891a850a89184908484a140a1a981a381a0818031) = box17503_11_gram1743_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x90a29081a941a041a9809180409891a2905221a092a8a2859285a943954354a19381438182a053a891a850a89184908484a140a1a981a381a0818031 box17503_11_gram1743_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x90a29081a941a041a9809180409891a2905221a092a8a2859285a943954354a19381438182a053a891a850a8 box17503_11_gram1743_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x90a29081a941a041a9809180409891a2905221a092a8a2859285a943 box17503_11_gram1743_run16_eq (box17503_11_gram1743_run24_eq)))

def box17503_11_gram1743 : Tree 11 := .close 30 0x90a29081a941a041a9809180409891a2905221a092a8a2859285a943954354a19381438182a053a891a850a89184908484a140a1a981a381a0818031
private theorem box17503_11_gram1743_checked : box17503_11_gram1743.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1741_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1743_run (by decide +kernel)

def box17503_11_gram1741 : Tree 11 := .split 12 0xa28582a0a285904182a0a28591a482a04081a25151a884a1 1 8 (138831440114157) box17503_11_gram1742 box17503_11_gram1743
private theorem box17503_11_gram1741_checked : box17503_11_gram1741.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1740_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1741_run box17503_11_gram1741_left_eq box17503_11_gram1741_right_eq box17503_11_gram1742_checked box17503_11_gram1743_checked

private def box17503_11_gram1744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1740_right.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a25151a8a081))).map Grid.toRows)
private def box17503_11_gram1744_run0 : Option (Grid 11) := box17503_11_gram1744_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1744_run0_eq : (box17503_11_gram1740_right.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a25151a8a081)) = box17503_11_gram1744_run0 := by decide +kernel

private theorem box17503_11_gram1744_run : box17503_11_gram1740_right.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a25151a8a081) = box17503_11_gram1744_run0 :=
  box17503_11_gram1744_run0_eq

private def box17503_11_gram1744_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1744_run0 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram1744_left : Option (Grid 11) := box17503_11_gram1744_leftRows.map Grid.ofRows
private theorem box17503_11_gram1744_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1744_run0 0 0 1 8 (138831440114157) false = box17503_11_gram1744_left := by decide +kernel

private def box17503_11_gram1744_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1744_run0 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram1744_right : Option (Grid 11) := box17503_11_gram1744_rightRows.map Grid.ofRows
private theorem box17503_11_gram1744_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1744_run0 0 0 1 8 (138831440114157) true = box17503_11_gram1744_right := by decide +kernel

private def box17503_11_gram1745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1744_left.bind (run row17503Orientation.signs 8 0x8094905240819285954354a19381438182a053a851a850a8918484a1a381a081))).map Grid.toRows)
private def box17503_11_gram1745_run0 : Option (Grid 11) := box17503_11_gram1745_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1745_run0_eq : (box17503_11_gram1744_left.bind (run row17503Orientation.signs 8 0x8094905240819285954354a19381438182a053a851a850a8918484a1a381a081)) = box17503_11_gram1745_run0 := by decide +kernel

private def box17503_11_gram1745_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1745_run0.bind (run row17503Orientation.signs 8 0x8094905240819285954354a193814381))).map Grid.toRows)
private def box17503_11_gram1745_run8 : Option (Grid 11) := box17503_11_gram1745_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1745_run8_eq : (box17503_11_gram1745_run0.bind (run row17503Orientation.signs 8 0x8094905240819285954354a193814381)) = box17503_11_gram1745_run8 := by decide +kernel

private theorem box17503_11_gram1745_run : box17503_11_gram1744_left.bind (run row17503Orientation.signs 16 0x8094905240819285954354a19381438182a053a851a850a8918484a1a381a081) = box17503_11_gram1745_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x8094905240819285954354a19381438182a053a851a850a8918484a1a381a081 box17503_11_gram1745_run0_eq (box17503_11_gram1745_run8_eq)

def box17503_11_gram1745 : Tree 11 := .close 16 0x8094905240819285954354a19381438182a053a851a850a8918484a1a381a081
private theorem box17503_11_gram1745_checked : box17503_11_gram1745.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1744_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1745_run (by decide +kernel)

private def box17503_11_gram1746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1744_right.bind (run row17503Orientation.signs 8 0x8094905292a89285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_11_gram1746_run0 : Option (Grid 11) := box17503_11_gram1746_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1746_run0_eq : (box17503_11_gram1744_right.bind (run row17503Orientation.signs 8 0x8094905292a89285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031)) = box17503_11_gram1746_run0 := by decide +kernel

private def box17503_11_gram1746_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1746_run0.bind (run row17503Orientation.signs 8 0x8094905292a89285a943954354a1a981938143814081))).map Grid.toRows)
private def box17503_11_gram1746_run8 : Option (Grid 11) := box17503_11_gram1746_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1746_run8_eq : (box17503_11_gram1746_run0.bind (run row17503Orientation.signs 8 0x8094905292a89285a943954354a1a981938143814081)) = box17503_11_gram1746_run8 := by decide +kernel

private def box17503_11_gram1746_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1746_run8.bind (run row17503Orientation.signs 3 0x8094905292a8))).map Grid.toRows)
private def box17503_11_gram1746_run16 : Option (Grid 11) := box17503_11_gram1746_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1746_run16_eq : (box17503_11_gram1746_run8.bind (run row17503Orientation.signs 3 0x8094905292a8)) = box17503_11_gram1746_run16 := by decide +kernel

private theorem box17503_11_gram1746_run : box17503_11_gram1744_right.bind (run row17503Orientation.signs 19 0x8094905292a89285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031) = box17503_11_gram1746_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x8094905292a89285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031 box17503_11_gram1746_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x8094905292a89285a943954354a1a981938143814081 box17503_11_gram1746_run8_eq (box17503_11_gram1746_run16_eq))

def box17503_11_gram1746 : Tree 11 := .close 19 0x8094905292a89285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031
private theorem box17503_11_gram1746_checked : box17503_11_gram1746.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1744_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1746_run (by decide +kernel)

def box17503_11_gram1744 : Tree 11 := .split 7 0xa28582a0a28582a0a25151a8a081 1 8 (138831440114157) box17503_11_gram1745 box17503_11_gram1746
private theorem box17503_11_gram1744_checked : box17503_11_gram1744.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1740_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1744_run box17503_11_gram1744_left_eq box17503_11_gram1744_right_eq box17503_11_gram1745_checked box17503_11_gram1746_checked

def box17503_11_gram1740 : Tree 11 := .split 2 0x51a4a081 8 10 (-62136645636466) box17503_11_gram1741 box17503_11_gram1744
private theorem box17503_11_gram1740_checked : box17503_11_gram1740.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1739_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1740_run box17503_11_gram1740_left_eq box17503_11_gram1740_right_eq box17503_11_gram1741_checked box17503_11_gram1744_checked

private def box17503_11_gram1747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1739_right.bind (run row17503Orientation.signs 2 0x51a4a041))).map Grid.toRows)
private def box17503_11_gram1747_run0 : Option (Grid 11) := box17503_11_gram1747_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1747_run0_eq : (box17503_11_gram1739_right.bind (run row17503Orientation.signs 2 0x51a4a041)) = box17503_11_gram1747_run0 := by decide +kernel

private theorem box17503_11_gram1747_run : box17503_11_gram1739_right.bind (run row17503Orientation.signs 2 0x51a4a041) = box17503_11_gram1747_run0 :=
  box17503_11_gram1747_run0_eq

private def box17503_11_gram1747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1747_run0 0 0 8 10 (-62136645636466) false).map Grid.toRows)
private def box17503_11_gram1747_left : Option (Grid 11) := box17503_11_gram1747_leftRows.map Grid.ofRows
private theorem box17503_11_gram1747_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1747_run0 0 0 8 10 (-62136645636466) false = box17503_11_gram1747_left := by decide +kernel

private def box17503_11_gram1747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1747_run0 0 0 8 10 (-62136645636466) true).map Grid.toRows)
private def box17503_11_gram1747_right : Option (Grid 11) := box17503_11_gram1747_rightRows.map Grid.ofRows
private theorem box17503_11_gram1747_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1747_run0 0 0 8 10 (-62136645636466) true = box17503_11_gram1747_right := by decide +kernel

private def box17503_11_gram1748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1747_left.bind (run row17503Orientation.signs 5 0xa25191a851a891a484a1))).map Grid.toRows)
private def box17503_11_gram1748_run0 : Option (Grid 11) := box17503_11_gram1748_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1748_run0_eq : (box17503_11_gram1747_left.bind (run row17503Orientation.signs 5 0xa25191a851a891a484a1)) = box17503_11_gram1748_run0 := by decide +kernel

private theorem box17503_11_gram1748_run : box17503_11_gram1747_left.bind (run row17503Orientation.signs 5 0xa25191a851a891a484a1) = box17503_11_gram1748_run0 :=
  box17503_11_gram1748_run0_eq

private def box17503_11_gram1748_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1748_run0 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram1748_left : Option (Grid 11) := box17503_11_gram1748_leftRows.map Grid.ofRows
private theorem box17503_11_gram1748_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1748_run0 0 0 1 8 (138831440114157) false = box17503_11_gram1748_left := by decide +kernel

private def box17503_11_gram1748_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1748_run0 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram1748_right : Option (Grid 11) := box17503_11_gram1748_rightRows.map Grid.ofRows
private theorem box17503_11_gram1748_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1748_run0 0 0 1 8 (138831440114157) true = box17503_11_gram1748_right := by decide +kernel

private def box17503_11_gram1749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1748_left.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a095a8a285a943954354a1438182a053a851a850a884a140a1a981a3819381a0818031))).map Grid.toRows)
private def box17503_11_gram1749_run0 : Option (Grid 11) := box17503_11_gram1749_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1749_run0_eq : (box17503_11_gram1748_left.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a095a8a285a943954354a1438182a053a851a850a884a140a1a981a3819381a0818031)) = box17503_11_gram1749_run0 := by decide +kernel

private def box17503_11_gram1749_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1749_run0.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a095a8a285a943954354a1438182a053a851a8))).map Grid.toRows)
private def box17503_11_gram1749_run8 : Option (Grid 11) := box17503_11_gram1749_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1749_run8_eq : (box17503_11_gram1749_run0.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a095a8a285a943954354a1438182a053a851a8)) = box17503_11_gram1749_run8 := by decide +kernel

private def box17503_11_gram1749_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1749_run8.bind (run row17503Orientation.signs 7 0x809490a29052a285928582a095a8))).map Grid.toRows)
private def box17503_11_gram1749_run16 : Option (Grid 11) := box17503_11_gram1749_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1749_run16_eq : (box17503_11_gram1749_run8.bind (run row17503Orientation.signs 7 0x809490a29052a285928582a095a8)) = box17503_11_gram1749_run16 := by decide +kernel

private theorem box17503_11_gram1749_run : box17503_11_gram1748_left.bind (run row17503Orientation.signs 23 0x809490a29052a285928582a095a8a285a943954354a1438182a053a851a850a884a140a1a981a3819381a0818031) = box17503_11_gram1749_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x809490a29052a285928582a095a8a285a943954354a1438182a053a851a850a884a140a1a981a3819381a0818031 box17503_11_gram1749_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x809490a29052a285928582a095a8a285a943954354a1438182a053a851a8 box17503_11_gram1749_run8_eq (box17503_11_gram1749_run16_eq))

def box17503_11_gram1749 : Tree 11 := .close 23 0x809490a29052a285928582a095a8a285a943954354a1438182a053a851a850a884a140a1a981a3819381a0818031
private theorem box17503_11_gram1749_checked : box17503_11_gram1749.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1748_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1749_run (by decide +kernel)

private def box17503_11_gram1750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1748_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29891a4a941a28091809130213032a8829591a49052908195a8a2859285a94382a095a893a8a285a943954354a14381903182a093a853a850a891a4a94384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_11_gram1750_run0 : Option (Grid 11) := box17503_11_gram1750_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1750_run0_eq : (box17503_11_gram1748_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29891a4a941a28091809130213032a8829591a49052908195a8a2859285a94382a095a893a8a285a943954354a14381903182a093a853a850a891a4a94384a1a981a38193814381a0818031)) = box17503_11_gram1750_run0 := by decide +kernel

private def box17503_11_gram1750_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1750_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29891a4a941a28091809130213032a8829591a49052908195a8a2859285a94382a095a893a8a285a943954354a14381903182a093a853a850a891a4))).map Grid.toRows)
private def box17503_11_gram1750_run8 : Option (Grid 11) := box17503_11_gram1750_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1750_run8_eq : (box17503_11_gram1750_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29891a4a941a28091809130213032a8829591a49052908195a8a2859285a94382a095a893a8a285a943954354a14381903182a093a853a850a891a4)) = box17503_11_gram1750_run8 := by decide +kernel

private def box17503_11_gram1750_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1750_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29891a4a941a28091809130213032a8829591a49052908195a8a2859285a94382a095a893a8a285a9439543))).map Grid.toRows)
private def box17503_11_gram1750_run16 : Option (Grid 11) := box17503_11_gram1750_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1750_run16_eq : (box17503_11_gram1750_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29891a4a941a28091809130213032a8829591a49052908195a8a2859285a94382a095a893a8a285a9439543)) = box17503_11_gram1750_run16 := by decide +kernel

private def box17503_11_gram1750_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1750_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29891a4a941a28091809130213032a8829591a49052908195a8a285))).map Grid.toRows)
private def box17503_11_gram1750_run24 : Option (Grid 11) := box17503_11_gram1750_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1750_run24_eq : (box17503_11_gram1750_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29891a4a941a28091809130213032a8829591a49052908195a8a285)) = box17503_11_gram1750_run24 := by decide +kernel

private def box17503_11_gram1750_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1750_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29891a4a941a28091809130))).map Grid.toRows)
private def box17503_11_gram1750_run32 : Option (Grid 11) := box17503_11_gram1750_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1750_run32_eq : (box17503_11_gram1750_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29891a4a941a28091809130)) = box17503_11_gram1750_run32 := by decide +kernel

private def box17503_11_gram1750_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1750_run32.bind (run row17503Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box17503_11_gram1750_run40 : Option (Grid 11) := box17503_11_gram1750_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1750_run40_eq : (box17503_11_gram1750_run32.bind (run row17503Orientation.signs 2 0x321032a9)) = box17503_11_gram1750_run40 := by decide +kernel

private theorem box17503_11_gram1750_run : box17503_11_gram1748_right.bind (run row17503Orientation.signs 42 0x321032a921a993a8a29891a4a941a28091809130213032a8829591a49052908195a8a2859285a94382a095a893a8a285a943954354a14381903182a093a853a850a891a4a94384a1a981a38193814381a0818031) = box17503_11_gram1750_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x321032a921a993a8a29891a4a941a28091809130213032a8829591a49052908195a8a2859285a94382a095a893a8a285a943954354a14381903182a093a853a850a891a4a94384a1a981a38193814381a0818031 box17503_11_gram1750_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x321032a921a993a8a29891a4a941a28091809130213032a8829591a49052908195a8a2859285a94382a095a893a8a285a943954354a14381903182a093a853a850a891a4 box17503_11_gram1750_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x321032a921a993a8a29891a4a941a28091809130213032a8829591a49052908195a8a2859285a94382a095a893a8a285a9439543 box17503_11_gram1750_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x321032a921a993a8a29891a4a941a28091809130213032a8829591a49052908195a8a285 box17503_11_gram1750_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a921a993a8a29891a4a941a28091809130 box17503_11_gram1750_run32_eq (box17503_11_gram1750_run40_eq)))))

def box17503_11_gram1750 : Tree 11 := .close 42 0x321032a921a993a8a29891a4a941a28091809130213032a8829591a49052908195a8a2859285a94382a095a893a8a285a943954354a14381903182a093a853a850a891a4a94384a1a981a38193814381a0818031
private theorem box17503_11_gram1750_checked : box17503_11_gram1750.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1748_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1750_run (by decide +kernel)

def box17503_11_gram1748 : Tree 11 := .split 5 0xa25191a851a891a484a1 1 8 (138831440114157) box17503_11_gram1749 box17503_11_gram1750
private theorem box17503_11_gram1748_checked : box17503_11_gram1748.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1747_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1748_run box17503_11_gram1748_left_eq box17503_11_gram1748_right_eq box17503_11_gram1749_checked box17503_11_gram1750_checked

private def box17503_11_gram1751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1747_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a25151a8a081))).map Grid.toRows)
private def box17503_11_gram1751_run0 : Option (Grid 11) := box17503_11_gram1751_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1751_run0_eq : (box17503_11_gram1747_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a25151a8a081)) = box17503_11_gram1751_run0 := by decide +kernel

private def box17503_11_gram1751_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1751_run0.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285))).map Grid.toRows)
private def box17503_11_gram1751_run8 : Option (Grid 11) := box17503_11_gram1751_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1751_run8_eq : (box17503_11_gram1751_run0.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285)) = box17503_11_gram1751_run8 := by decide +kernel

private theorem box17503_11_gram1751_run : box17503_11_gram1747_right.bind (run row17503Orientation.signs 13 0xa28582a0a28582a0a28582a0a28582a0a28582a0a25151a8a081) = box17503_11_gram1751_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa28582a0a28582a0a28582a0a28582a0a28582a0a25151a8a081 box17503_11_gram1751_run0_eq (box17503_11_gram1751_run8_eq)

private def box17503_11_gram1751_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1751_run8 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram1751_left : Option (Grid 11) := box17503_11_gram1751_leftRows.map Grid.ofRows
private theorem box17503_11_gram1751_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1751_run8 0 0 1 8 (138831440114157) false = box17503_11_gram1751_left := by decide +kernel

private def box17503_11_gram1751_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1751_run8 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram1751_right : Option (Grid 11) := box17503_11_gram1751_rightRows.map Grid.ofRows
private theorem box17503_11_gram1751_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1751_run8 0 0 1 8 (138831440114157) true = box17503_11_gram1751_right := by decide +kernel

private def box17503_11_gram1752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1751_left.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_11_gram1752_run0 : Option (Grid 11) := box17503_11_gram1752_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1752_run0_eq : (box17503_11_gram1751_left.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031)) = box17503_11_gram1752_run0 := by decide +kernel

private def box17503_11_gram1752_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1752_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a981938143814081))).map Grid.toRows)
private def box17503_11_gram1752_run8 : Option (Grid 11) := box17503_11_gram1752_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1752_run8_eq : (box17503_11_gram1752_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a981938143814081)) = box17503_11_gram1752_run8 := by decide +kernel

private def box17503_11_gram1752_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1752_run8.bind (run row17503Orientation.signs 4 0x8094905292a8a285))).map Grid.toRows)
private def box17503_11_gram1752_run16 : Option (Grid 11) := box17503_11_gram1752_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1752_run16_eq : (box17503_11_gram1752_run8.bind (run row17503Orientation.signs 4 0x8094905292a8a285)) = box17503_11_gram1752_run16 := by decide +kernel

private theorem box17503_11_gram1752_run : box17503_11_gram1751_left.bind (run row17503Orientation.signs 20 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031) = box17503_11_gram1752_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031 box17503_11_gram1752_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x8094905292a8a2859285a943954354a1a981938143814081 box17503_11_gram1752_run8_eq (box17503_11_gram1752_run16_eq))

def box17503_11_gram1752 : Tree 11 := .close 20 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031
private theorem box17503_11_gram1752_checked : box17503_11_gram1752.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1751_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1752_run (by decide +kernel)

private def box17503_11_gram1753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1751_right.bind (run row17503Orientation.signs 8 0x904390a292a14081a941a041918021308410431032a993a890a8409891a4a943905293a892a8a2859285a943954354a1a98193814381408182a053a891a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_11_gram1753_run0 : Option (Grid 11) := box17503_11_gram1753_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1753_run0_eq : (box17503_11_gram1751_right.bind (run row17503Orientation.signs 8 0x904390a292a14081a941a041918021308410431032a993a890a8409891a4a943905293a892a8a2859285a943954354a1a98193814381408182a053a891a850a8918484a1a381a0818031)) = box17503_11_gram1753_run0 := by decide +kernel

private def box17503_11_gram1753_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1753_run0.bind (run row17503Orientation.signs 8 0x904390a292a14081a941a041918021308410431032a993a890a8409891a4a943905293a892a8a2859285a943954354a1a98193814381408182a0))).map Grid.toRows)
private def box17503_11_gram1753_run8 : Option (Grid 11) := box17503_11_gram1753_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1753_run8_eq : (box17503_11_gram1753_run0.bind (run row17503Orientation.signs 8 0x904390a292a14081a941a041918021308410431032a993a890a8409891a4a943905293a892a8a2859285a943954354a1a98193814381408182a0)) = box17503_11_gram1753_run8 := by decide +kernel

private def box17503_11_gram1753_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1753_run8.bind (run row17503Orientation.signs 8 0x904390a292a14081a941a041918021308410431032a993a890a8409891a4a943905293a892a8a2859285))).map Grid.toRows)
private def box17503_11_gram1753_run16 : Option (Grid 11) := box17503_11_gram1753_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1753_run16_eq : (box17503_11_gram1753_run8.bind (run row17503Orientation.signs 8 0x904390a292a14081a941a041918021308410431032a993a890a8409891a4a943905293a892a8a2859285)) = box17503_11_gram1753_run16 := by decide +kernel

private def box17503_11_gram1753_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1753_run16.bind (run row17503Orientation.signs 8 0x904390a292a14081a941a041918021308410431032a993a890a8))).map Grid.toRows)
private def box17503_11_gram1753_run24 : Option (Grid 11) := box17503_11_gram1753_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1753_run24_eq : (box17503_11_gram1753_run16.bind (run row17503Orientation.signs 8 0x904390a292a14081a941a041918021308410431032a993a890a8)) = box17503_11_gram1753_run24 := by decide +kernel

private def box17503_11_gram1753_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1753_run24.bind (run row17503Orientation.signs 5 0x904390a292a14081a941))).map Grid.toRows)
private def box17503_11_gram1753_run32 : Option (Grid 11) := box17503_11_gram1753_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1753_run32_eq : (box17503_11_gram1753_run24.bind (run row17503Orientation.signs 5 0x904390a292a14081a941)) = box17503_11_gram1753_run32 := by decide +kernel

private theorem box17503_11_gram1753_run : box17503_11_gram1751_right.bind (run row17503Orientation.signs 37 0x904390a292a14081a941a041918021308410431032a993a890a8409891a4a943905293a892a8a2859285a943954354a1a98193814381408182a053a891a850a8918484a1a381a0818031) = box17503_11_gram1753_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x904390a292a14081a941a041918021308410431032a993a890a8409891a4a943905293a892a8a2859285a943954354a1a98193814381408182a053a891a850a8918484a1a381a0818031 box17503_11_gram1753_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x904390a292a14081a941a041918021308410431032a993a890a8409891a4a943905293a892a8a2859285a943954354a1a98193814381408182a0 box17503_11_gram1753_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x904390a292a14081a941a041918021308410431032a993a890a8409891a4a943905293a892a8a2859285 box17503_11_gram1753_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x904390a292a14081a941a041918021308410431032a993a890a8 box17503_11_gram1753_run24_eq (box17503_11_gram1753_run32_eq))))

def box17503_11_gram1753 : Tree 11 := .close 37 0x904390a292a14081a941a041918021308410431032a993a890a8409891a4a943905293a892a8a2859285a943954354a1a98193814381408182a053a891a850a8918484a1a381a0818031
private theorem box17503_11_gram1753_checked : box17503_11_gram1753.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1751_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1753_run (by decide +kernel)

def box17503_11_gram1751 : Tree 11 := .split 13 0xa28582a0a28582a0a28582a0a28582a0a28582a0a25151a8a081 1 8 (138831440114157) box17503_11_gram1752 box17503_11_gram1753
private theorem box17503_11_gram1751_checked : box17503_11_gram1751.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1747_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1751_run box17503_11_gram1751_left_eq box17503_11_gram1751_right_eq box17503_11_gram1752_checked box17503_11_gram1753_checked

def box17503_11_gram1747 : Tree 11 := .split 2 0x51a4a041 8 10 (-62136645636466) box17503_11_gram1748 box17503_11_gram1751
private theorem box17503_11_gram1747_checked : box17503_11_gram1747.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1739_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1747_run box17503_11_gram1747_left_eq box17503_11_gram1747_right_eq box17503_11_gram1748_checked box17503_11_gram1751_checked

def box17503_11_gram1739 : Tree 11 := .split 1 0x8031 1 10 (161947168607978) box17503_11_gram1740 box17503_11_gram1747
private theorem box17503_11_gram1739_checked : box17503_11_gram1739.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1731_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1739_run box17503_11_gram1739_left_eq box17503_11_gram1739_right_eq box17503_11_gram1740_checked box17503_11_gram1747_checked

def box17503_11_gram1731 : Tree 11 := .split 0 0x0 1 8 (126722505192529) box17503_11_gram1732 box17503_11_gram1739
theorem box17503_11_gram1731_checked : box17503_11_gram1731.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1699_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1731_run box17503_11_gram1731_left_eq box17503_11_gram1731_right_eq box17503_11_gram1732_checked box17503_11_gram1739_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
