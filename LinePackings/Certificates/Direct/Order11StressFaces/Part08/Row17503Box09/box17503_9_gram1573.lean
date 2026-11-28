module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_9_gram1573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1531_right.bind (run row17503Orientation.signs 4 0x91a4a94191a8a371))).map Grid.toRows)
private def box17503_9_gram1573_run0 : Option (Grid 11) := box17503_9_gram1573_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1573_run0_eq : (box17503_9_gram1531_right.bind (run row17503Orientation.signs 4 0x91a4a94191a8a371)) = box17503_9_gram1573_run0 := by decide +kernel

private theorem box17503_9_gram1573_run : box17503_9_gram1531_right.bind (run row17503Orientation.signs 4 0x91a4a94191a8a371) = box17503_9_gram1573_run0 :=
  box17503_9_gram1573_run0_eq

private def box17503_9_gram1573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1573_run0 0 0 8 10 (-72774703502951) false).map Grid.toRows)
private def box17503_9_gram1573_left : Option (Grid 11) := box17503_9_gram1573_leftRows.map Grid.ofRows
private theorem box17503_9_gram1573_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1573_run0 0 0 8 10 (-72774703502951) false = box17503_9_gram1573_left := by decide +kernel

private def box17503_9_gram1573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1573_run0 0 0 8 10 (-72774703502951) true).map Grid.toRows)
private def box17503_9_gram1573_right : Option (Grid 11) := box17503_9_gram1573_rightRows.map Grid.ofRows
private theorem box17503_9_gram1573_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1573_run0 0 0 8 10 (-72774703502951) true = box17503_9_gram1573_right := by decide +kernel

private def box17503_9_gram1574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1573_left.bind (run row17503Orientation.signs 8 0x90525042923190313240913021309310321095a893a850984296329591a454a390626052439192714251a941903150316480215097a895a893a853a86598519886a791a451a4608454a3a1837183605287a184a140a18491a391a941a03180315031648081a995a893a853a8519886a7a69791a451a454a3a18340a18491a3914391a94181a997a893a853a891a495a3a18387a19381a941a031a31053a891a891a4a183a981a081))).map Grid.toRows)
private def box17503_9_gram1574_run0 : Option (Grid 11) := box17503_9_gram1574_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1574_run0_eq : (box17503_9_gram1573_left.bind (run row17503Orientation.signs 8 0x90525042923190313240913021309310321095a893a850984296329591a454a390626052439192714251a941903150316480215097a895a893a853a86598519886a791a451a4608454a3a1837183605287a184a140a18491a391a941a03180315031648081a995a893a853a8519886a7a69791a451a454a3a18340a18491a3914391a94181a997a893a853a891a495a3a18387a19381a941a031a31053a891a891a4a183a981a081)) = box17503_9_gram1574_run0 := by decide +kernel

private def box17503_9_gram1574_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1574_run0.bind (run row17503Orientation.signs 8 0x90525042923190313240913021309310321095a893a850984296329591a454a390626052439192714251a941903150316480215097a895a893a853a86598519886a791a451a4608454a3a1837183605287a184a140a18491a391a941a03180315031648081a995a893a853a8519886a7a69791a451a454a3a18340a18491a3914391a94181a997a893a853a891a495a3a18387a19381a941))).map Grid.toRows)
private def box17503_9_gram1574_run8 : Option (Grid 11) := box17503_9_gram1574_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1574_run8_eq : (box17503_9_gram1574_run0.bind (run row17503Orientation.signs 8 0x90525042923190313240913021309310321095a893a850984296329591a454a390626052439192714251a941903150316480215097a895a893a853a86598519886a791a451a4608454a3a1837183605287a184a140a18491a391a941a03180315031648081a995a893a853a8519886a7a69791a451a454a3a18340a18491a3914391a94181a997a893a853a891a495a3a18387a19381a941)) = box17503_9_gram1574_run8 := by decide +kernel

private def box17503_9_gram1574_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1574_run8.bind (run row17503Orientation.signs 8 0x90525042923190313240913021309310321095a893a850984296329591a454a390626052439192714251a941903150316480215097a895a893a853a86598519886a791a451a4608454a3a1837183605287a184a140a18491a391a941a03180315031648081a995a893a853a8519886a7a69791a451a454a3a18340a18491a3914391a94181a997a8))).map Grid.toRows)
private def box17503_9_gram1574_run16 : Option (Grid 11) := box17503_9_gram1574_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1574_run16_eq : (box17503_9_gram1574_run8.bind (run row17503Orientation.signs 8 0x90525042923190313240913021309310321095a893a850984296329591a454a390626052439192714251a941903150316480215097a895a893a853a86598519886a791a451a4608454a3a1837183605287a184a140a18491a391a941a03180315031648081a995a893a853a8519886a7a69791a451a454a3a18340a18491a3914391a94181a997a8)) = box17503_9_gram1574_run16 := by decide +kernel

private def box17503_9_gram1574_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1574_run16.bind (run row17503Orientation.signs 8 0x90525042923190313240913021309310321095a893a850984296329591a454a390626052439192714251a941903150316480215097a895a893a853a86598519886a791a451a4608454a3a1837183605287a184a140a18491a391a941a03180315031648081a995a893a853a8519886a7a69791a451a454a3))).map Grid.toRows)
private def box17503_9_gram1574_run24 : Option (Grid 11) := box17503_9_gram1574_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1574_run24_eq : (box17503_9_gram1574_run16.bind (run row17503Orientation.signs 8 0x90525042923190313240913021309310321095a893a850984296329591a454a390626052439192714251a941903150316480215097a895a893a853a86598519886a791a451a4608454a3a1837183605287a184a140a18491a391a941a03180315031648081a995a893a853a8519886a7a69791a451a454a3)) = box17503_9_gram1574_run24 := by decide +kernel

private def box17503_9_gram1574_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1574_run24.bind (run row17503Orientation.signs 8 0x90525042923190313240913021309310321095a893a850984296329591a454a390626052439192714251a941903150316480215097a895a893a853a86598519886a791a451a4608454a3a1837183605287a184a140a18491a391a941a03180315031648081a995a8))).map Grid.toRows)
private def box17503_9_gram1574_run32 : Option (Grid 11) := box17503_9_gram1574_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1574_run32_eq : (box17503_9_gram1574_run24.bind (run row17503Orientation.signs 8 0x90525042923190313240913021309310321095a893a850984296329591a454a390626052439192714251a941903150316480215097a895a893a853a86598519886a791a451a4608454a3a1837183605287a184a140a18491a391a941a03180315031648081a995a8)) = box17503_9_gram1574_run32 := by decide +kernel

private def box17503_9_gram1574_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1574_run32.bind (run row17503Orientation.signs 8 0x90525042923190313240913021309310321095a893a850984296329591a454a390626052439192714251a941903150316480215097a895a893a853a86598519886a791a451a4608454a3a1837183605287a184a140a18491))).map Grid.toRows)
private def box17503_9_gram1574_run40 : Option (Grid 11) := box17503_9_gram1574_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1574_run40_eq : (box17503_9_gram1574_run32.bind (run row17503Orientation.signs 8 0x90525042923190313240913021309310321095a893a850984296329591a454a390626052439192714251a941903150316480215097a895a893a853a86598519886a791a451a4608454a3a1837183605287a184a140a18491)) = box17503_9_gram1574_run40 := by decide +kernel

private def box17503_9_gram1574_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1574_run40.bind (run row17503Orientation.signs 8 0x90525042923190313240913021309310321095a893a850984296329591a454a390626052439192714251a941903150316480215097a895a893a853a86598519886a791a451a46084))).map Grid.toRows)
private def box17503_9_gram1574_run48 : Option (Grid 11) := box17503_9_gram1574_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1574_run48_eq : (box17503_9_gram1574_run40.bind (run row17503Orientation.signs 8 0x90525042923190313240913021309310321095a893a850984296329591a454a390626052439192714251a941903150316480215097a895a893a853a86598519886a791a451a46084)) = box17503_9_gram1574_run48 := by decide +kernel

private def box17503_9_gram1574_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1574_run48.bind (run row17503Orientation.signs 8 0x90525042923190313240913021309310321095a893a850984296329591a454a390626052439192714251a941903150316480215097a895a8))).map Grid.toRows)
private def box17503_9_gram1574_run56 : Option (Grid 11) := box17503_9_gram1574_run56Rows.map Grid.ofRows
private theorem box17503_9_gram1574_run56_eq : (box17503_9_gram1574_run48.bind (run row17503Orientation.signs 8 0x90525042923190313240913021309310321095a893a850984296329591a454a390626052439192714251a941903150316480215097a895a8)) = box17503_9_gram1574_run56 := by decide +kernel

private def box17503_9_gram1574_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1574_run56.bind (run row17503Orientation.signs 8 0x90525042923190313240913021309310321095a893a850984296329591a454a39062605243919271))).map Grid.toRows)
private def box17503_9_gram1574_run64 : Option (Grid 11) := box17503_9_gram1574_run64Rows.map Grid.ofRows
private theorem box17503_9_gram1574_run64_eq : (box17503_9_gram1574_run56.bind (run row17503Orientation.signs 8 0x90525042923190313240913021309310321095a893a850984296329591a454a39062605243919271)) = box17503_9_gram1574_run64 := by decide +kernel

private def box17503_9_gram1574_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1574_run64.bind (run row17503Orientation.signs 8 0x90525042923190313240913021309310321095a893a85098))).map Grid.toRows)
private def box17503_9_gram1574_run72 : Option (Grid 11) := box17503_9_gram1574_run72Rows.map Grid.ofRows
private theorem box17503_9_gram1574_run72_eq : (box17503_9_gram1574_run64.bind (run row17503Orientation.signs 8 0x90525042923190313240913021309310321095a893a85098)) = box17503_9_gram1574_run72 := by decide +kernel

private def box17503_9_gram1574_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1574_run72.bind (run row17503Orientation.signs 4 0x9052504292319031))).map Grid.toRows)
private def box17503_9_gram1574_run80 : Option (Grid 11) := box17503_9_gram1574_run80Rows.map Grid.ofRows
private theorem box17503_9_gram1574_run80_eq : (box17503_9_gram1574_run72.bind (run row17503Orientation.signs 4 0x9052504292319031)) = box17503_9_gram1574_run80 := by decide +kernel

private theorem box17503_9_gram1574_run : box17503_9_gram1573_left.bind (run row17503Orientation.signs 84 0x90525042923190313240913021309310321095a893a850984296329591a454a390626052439192714251a941903150316480215097a895a893a853a86598519886a791a451a4608454a3a1837183605287a184a140a18491a391a941a03180315031648081a995a893a853a8519886a7a69791a451a454a3a18340a18491a3914391a94181a997a893a853a891a495a3a18387a19381a941a031a31053a891a891a4a183a981a081) = box17503_9_gram1574_run80 :=
  run_from_eq row17503Orientation.signs 8 76 0x90525042923190313240913021309310321095a893a850984296329591a454a390626052439192714251a941903150316480215097a895a893a853a86598519886a791a451a4608454a3a1837183605287a184a140a18491a391a941a03180315031648081a995a893a853a8519886a7a69791a451a454a3a18340a18491a3914391a94181a997a893a853a891a495a3a18387a19381a941a031a31053a891a891a4a183a981a081 box17503_9_gram1574_run0_eq (run_from_eq row17503Orientation.signs 8 68 0x90525042923190313240913021309310321095a893a850984296329591a454a390626052439192714251a941903150316480215097a895a893a853a86598519886a791a451a4608454a3a1837183605287a184a140a18491a391a941a03180315031648081a995a893a853a8519886a7a69791a451a454a3a18340a18491a3914391a94181a997a893a853a891a495a3a18387a19381a941 box17503_9_gram1574_run8_eq (run_from_eq row17503Orientation.signs 8 60 0x90525042923190313240913021309310321095a893a850984296329591a454a390626052439192714251a941903150316480215097a895a893a853a86598519886a791a451a4608454a3a1837183605287a184a140a18491a391a941a03180315031648081a995a893a853a8519886a7a69791a451a454a3a18340a18491a3914391a94181a997a8 box17503_9_gram1574_run16_eq (run_from_eq row17503Orientation.signs 8 52 0x90525042923190313240913021309310321095a893a850984296329591a454a390626052439192714251a941903150316480215097a895a893a853a86598519886a791a451a4608454a3a1837183605287a184a140a18491a391a941a03180315031648081a995a893a853a8519886a7a69791a451a454a3 box17503_9_gram1574_run24_eq (run_from_eq row17503Orientation.signs 8 44 0x90525042923190313240913021309310321095a893a850984296329591a454a390626052439192714251a941903150316480215097a895a893a853a86598519886a791a451a4608454a3a1837183605287a184a140a18491a391a941a03180315031648081a995a8 box17503_9_gram1574_run32_eq (run_from_eq row17503Orientation.signs 8 36 0x90525042923190313240913021309310321095a893a850984296329591a454a390626052439192714251a941903150316480215097a895a893a853a86598519886a791a451a4608454a3a1837183605287a184a140a18491 box17503_9_gram1574_run40_eq (run_from_eq row17503Orientation.signs 8 28 0x90525042923190313240913021309310321095a893a850984296329591a454a390626052439192714251a941903150316480215097a895a893a853a86598519886a791a451a46084 box17503_9_gram1574_run48_eq (run_from_eq row17503Orientation.signs 8 20 0x90525042923190313240913021309310321095a893a850984296329591a454a390626052439192714251a941903150316480215097a895a8 box17503_9_gram1574_run56_eq (run_from_eq row17503Orientation.signs 8 12 0x90525042923190313240913021309310321095a893a850984296329591a454a39062605243919271 box17503_9_gram1574_run64_eq (run_from_eq row17503Orientation.signs 8 4 0x90525042923190313240913021309310321095a893a85098 box17503_9_gram1574_run72_eq (box17503_9_gram1574_run80_eq))))))))))

def box17503_9_gram1574 : Tree 11 := .close 84 0x90525042923190313240913021309310321095a893a850984296329591a454a390626052439192714251a941903150316480215097a895a893a853a86598519886a791a451a4608454a3a1837183605287a184a140a18491a391a941a03180315031648081a995a893a853a8519886a7a69791a451a454a3a18340a18491a3914391a94181a997a893a853a891a495a3a18387a19381a941a031a31053a891a891a4a183a981a081
private theorem box17503_9_gram1574_checked : box17503_9_gram1574.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1573_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1574_run (by decide +kernel)

private theorem box17503_9_gram1575_run : box17503_9_gram1573_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1573_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1573_right

private def box17503_9_gram1575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1573_right 0 0 1 8 (174126806918569) false).map Grid.toRows)
private def box17503_9_gram1575_left : Option (Grid 11) := box17503_9_gram1575_leftRows.map Grid.ofRows
private theorem box17503_9_gram1575_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1573_right 0 0 1 8 (174126806918569) false = box17503_9_gram1575_left := by decide +kernel

private def box17503_9_gram1575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1573_right 0 0 1 8 (174126806918569) true).map Grid.toRows)
private def box17503_9_gram1575_right : Option (Grid 11) := box17503_9_gram1575_rightRows.map Grid.ofRows
private theorem box17503_9_gram1575_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1573_right 0 0 1 8 (174126806918569) true = box17503_9_gram1575_right := by decide +kernel

private def box17503_9_gram1576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1575_left.bind (run row17503Orientation.signs 4 0x51a45198a0818031))).map Grid.toRows)
private def box17503_9_gram1576_run0 : Option (Grid 11) := box17503_9_gram1576_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1576_run0_eq : (box17503_9_gram1575_left.bind (run row17503Orientation.signs 4 0x51a45198a0818031)) = box17503_9_gram1576_run0 := by decide +kernel

private theorem box17503_9_gram1576_run : box17503_9_gram1575_left.bind (run row17503Orientation.signs 4 0x51a45198a0818031) = box17503_9_gram1576_run0 :=
  box17503_9_gram1576_run0_eq

private def box17503_9_gram1576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1576_run0 0 0 1 10 (185942216481569) false).map Grid.toRows)
private def box17503_9_gram1576_left : Option (Grid 11) := box17503_9_gram1576_leftRows.map Grid.ofRows
private theorem box17503_9_gram1576_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1576_run0 0 0 1 10 (185942216481569) false = box17503_9_gram1576_left := by decide +kernel

private def box17503_9_gram1576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1576_run0 0 0 1 10 (185942216481569) true).map Grid.toRows)
private def box17503_9_gram1576_right : Option (Grid 11) := box17503_9_gram1576_rightRows.map Grid.ofRows
private theorem box17503_9_gram1576_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1576_run0 0 0 1 10 (185942216481569) true = box17503_9_gram1576_right := by decide +kernel

private def box17503_9_gram1577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1576_left.bind (run row17503Orientation.signs 8 0x9543438193a853a884a554a150a1a371a94191a451a4718387a184a154a1a941a031))).map Grid.toRows)
private def box17503_9_gram1577_run0 : Option (Grid 11) := box17503_9_gram1577_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1577_run0_eq : (box17503_9_gram1576_left.bind (run row17503Orientation.signs 8 0x9543438193a853a884a554a150a1a371a94191a451a4718387a184a154a1a941a031)) = box17503_9_gram1577_run0 := by decide +kernel

private def box17503_9_gram1577_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1577_run0.bind (run row17503Orientation.signs 8 0x9543438193a853a884a554a150a1a371a941))).map Grid.toRows)
private def box17503_9_gram1577_run8 : Option (Grid 11) := box17503_9_gram1577_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1577_run8_eq : (box17503_9_gram1577_run0.bind (run row17503Orientation.signs 8 0x9543438193a853a884a554a150a1a371a941)) = box17503_9_gram1577_run8 := by decide +kernel

private def box17503_9_gram1577_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1577_run8.bind (run row17503Orientation.signs 1 0x9543))).map Grid.toRows)
private def box17503_9_gram1577_run16 : Option (Grid 11) := box17503_9_gram1577_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1577_run16_eq : (box17503_9_gram1577_run8.bind (run row17503Orientation.signs 1 0x9543)) = box17503_9_gram1577_run16 := by decide +kernel

private theorem box17503_9_gram1577_run : box17503_9_gram1576_left.bind (run row17503Orientation.signs 17 0x9543438193a853a884a554a150a1a371a94191a451a4718387a184a154a1a941a031) = box17503_9_gram1577_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x9543438193a853a884a554a150a1a371a94191a451a4718387a184a154a1a941a031 box17503_9_gram1577_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x9543438193a853a884a554a150a1a371a941 box17503_9_gram1577_run8_eq (box17503_9_gram1577_run16_eq))

private def box17503_9_gram1577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1577_run16 0 0 8 10 (-60200535394216) false).map Grid.toRows)
private def box17503_9_gram1577_left : Option (Grid 11) := box17503_9_gram1577_leftRows.map Grid.ofRows
private theorem box17503_9_gram1577_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1577_run16 0 0 8 10 (-60200535394216) false = box17503_9_gram1577_left := by decide +kernel

private def box17503_9_gram1577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1577_run16 0 0 8 10 (-60200535394216) true).map Grid.toRows)
private def box17503_9_gram1577_right : Option (Grid 11) := box17503_9_gram1577_rightRows.map Grid.ofRows
private theorem box17503_9_gram1577_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1577_run16 0 0 8 10 (-60200535394216) true = box17503_9_gram1577_right := by decide +kernel

private def box17503_9_gram1578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1577_left.bind (run row17503Orientation.signs 8 0x90525042429654a192717251425190316480215097a895a875a893a886a791a451a487a3605254a1a94191a851a850a887a184a140a1a081))).map Grid.toRows)
private def box17503_9_gram1578_run0 : Option (Grid 11) := box17503_9_gram1578_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1578_run0_eq : (box17503_9_gram1577_left.bind (run row17503Orientation.signs 8 0x90525042429654a192717251425190316480215097a895a875a893a886a791a451a487a3605254a1a94191a851a850a887a184a140a1a081)) = box17503_9_gram1578_run0 := by decide +kernel

private def box17503_9_gram1578_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1578_run0.bind (run row17503Orientation.signs 8 0x90525042429654a192717251425190316480215097a895a875a893a886a791a451a487a3605254a1))).map Grid.toRows)
private def box17503_9_gram1578_run8 : Option (Grid 11) := box17503_9_gram1578_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1578_run8_eq : (box17503_9_gram1578_run0.bind (run row17503Orientation.signs 8 0x90525042429654a192717251425190316480215097a895a875a893a886a791a451a487a3605254a1)) = box17503_9_gram1578_run8 := by decide +kernel

private def box17503_9_gram1578_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1578_run8.bind (run row17503Orientation.signs 8 0x90525042429654a192717251425190316480215097a895a8))).map Grid.toRows)
private def box17503_9_gram1578_run16 : Option (Grid 11) := box17503_9_gram1578_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1578_run16_eq : (box17503_9_gram1578_run8.bind (run row17503Orientation.signs 8 0x90525042429654a192717251425190316480215097a895a8)) = box17503_9_gram1578_run16 := by decide +kernel

private def box17503_9_gram1578_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1578_run16.bind (run row17503Orientation.signs 4 0x90525042429654a1))).map Grid.toRows)
private def box17503_9_gram1578_run24 : Option (Grid 11) := box17503_9_gram1578_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1578_run24_eq : (box17503_9_gram1578_run16.bind (run row17503Orientation.signs 4 0x90525042429654a1)) = box17503_9_gram1578_run24 := by decide +kernel

private theorem box17503_9_gram1578_run : box17503_9_gram1577_left.bind (run row17503Orientation.signs 28 0x90525042429654a192717251425190316480215097a895a875a893a886a791a451a487a3605254a1a94191a851a850a887a184a140a1a081) = box17503_9_gram1578_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x90525042429654a192717251425190316480215097a895a875a893a886a791a451a487a3605254a1a94191a851a850a887a184a140a1a081 box17503_9_gram1578_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x90525042429654a192717251425190316480215097a895a875a893a886a791a451a487a3605254a1 box17503_9_gram1578_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x90525042429654a192717251425190316480215097a895a8 box17503_9_gram1578_run16_eq (box17503_9_gram1578_run24_eq)))

def box17503_9_gram1578 : Tree 11 := .close 28 0x90525042429654a192717251425190316480215097a895a875a893a886a791a451a487a3605254a1a94191a851a850a887a184a140a1a081
private theorem box17503_9_gram1578_checked : box17503_9_gram1578.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1577_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1578_run (by decide +kernel)

private def box17503_9_gram1579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1577_right.bind (run row17503Orientation.signs 7 0x93a8a943438184a554a193a851a8))).map Grid.toRows)
private def box17503_9_gram1579_run0 : Option (Grid 11) := box17503_9_gram1579_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1579_run0_eq : (box17503_9_gram1577_right.bind (run row17503Orientation.signs 7 0x93a8a943438184a554a193a851a8)) = box17503_9_gram1579_run0 := by decide +kernel

private theorem box17503_9_gram1579_run : box17503_9_gram1577_right.bind (run row17503Orientation.signs 7 0x93a8a943438184a554a193a851a8) = box17503_9_gram1579_run0 :=
  box17503_9_gram1579_run0_eq

private def box17503_9_gram1579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1579_run0 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram1579_left : Option (Grid 11) := box17503_9_gram1579_leftRows.map Grid.ofRows
private theorem box17503_9_gram1579_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1579_run0 0 0 1 8 (161932018082701) false = box17503_9_gram1579_left := by decide +kernel

private def box17503_9_gram1579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1579_run0 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram1579_right : Option (Grid 11) := box17503_9_gram1579_rightRows.map Grid.ofRows
private theorem box17503_9_gram1579_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1579_run0 0 0 1 8 (161932018082701) true = box17503_9_gram1579_right := by decide +kernel

private def box17503_9_gram1580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1579_left.bind (run row17503Orientation.signs 8 0xa932a391a2919271a921a28091802130321032a8a098829591a4a293a943905243819271a25172519031215097a895a875a893a851a850a891a47183a94384a1a3814381a0818031))).map Grid.toRows)
private def box17503_9_gram1580_run0 : Option (Grid 11) := box17503_9_gram1580_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1580_run0_eq : (box17503_9_gram1579_left.bind (run row17503Orientation.signs 8 0xa932a391a2919271a921a28091802130321032a8a098829591a4a293a943905243819271a25172519031215097a895a875a893a851a850a891a47183a94384a1a3814381a0818031)) = box17503_9_gram1580_run0 := by decide +kernel

private def box17503_9_gram1580_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1580_run0.bind (run row17503Orientation.signs 8 0xa932a391a2919271a921a28091802130321032a8a098829591a4a293a943905243819271a25172519031215097a895a875a893a851a850a8))).map Grid.toRows)
private def box17503_9_gram1580_run8 : Option (Grid 11) := box17503_9_gram1580_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1580_run8_eq : (box17503_9_gram1580_run0.bind (run row17503Orientation.signs 8 0xa932a391a2919271a921a28091802130321032a8a098829591a4a293a943905243819271a25172519031215097a895a875a893a851a850a8)) = box17503_9_gram1580_run8 := by decide +kernel

private def box17503_9_gram1580_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1580_run8.bind (run row17503Orientation.signs 8 0xa932a391a2919271a921a28091802130321032a8a098829591a4a293a943905243819271a2517251))).map Grid.toRows)
private def box17503_9_gram1580_run16 : Option (Grid 11) := box17503_9_gram1580_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1580_run16_eq : (box17503_9_gram1580_run8.bind (run row17503Orientation.signs 8 0xa932a391a2919271a921a28091802130321032a8a098829591a4a293a943905243819271a2517251)) = box17503_9_gram1580_run16 := by decide +kernel

private def box17503_9_gram1580_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1580_run16.bind (run row17503Orientation.signs 8 0xa932a391a2919271a921a28091802130321032a8a0988295))).map Grid.toRows)
private def box17503_9_gram1580_run24 : Option (Grid 11) := box17503_9_gram1580_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1580_run24_eq : (box17503_9_gram1580_run16.bind (run row17503Orientation.signs 8 0xa932a391a2919271a921a28091802130321032a8a0988295)) = box17503_9_gram1580_run24 := by decide +kernel

private def box17503_9_gram1580_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1580_run24.bind (run row17503Orientation.signs 4 0xa932a391a2919271))).map Grid.toRows)
private def box17503_9_gram1580_run32 : Option (Grid 11) := box17503_9_gram1580_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1580_run32_eq : (box17503_9_gram1580_run24.bind (run row17503Orientation.signs 4 0xa932a391a2919271)) = box17503_9_gram1580_run32 := by decide +kernel

private theorem box17503_9_gram1580_run : box17503_9_gram1579_left.bind (run row17503Orientation.signs 36 0xa932a391a2919271a921a28091802130321032a8a098829591a4a293a943905243819271a25172519031215097a895a875a893a851a850a891a47183a94384a1a3814381a0818031) = box17503_9_gram1580_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa932a391a2919271a921a28091802130321032a8a098829591a4a293a943905243819271a25172519031215097a895a875a893a851a850a891a47183a94384a1a3814381a0818031 box17503_9_gram1580_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa932a391a2919271a921a28091802130321032a8a098829591a4a293a943905243819271a25172519031215097a895a875a893a851a850a8 box17503_9_gram1580_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa932a391a2919271a921a28091802130321032a8a098829591a4a293a943905243819271a2517251 box17503_9_gram1580_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa932a391a2919271a921a28091802130321032a8a0988295 box17503_9_gram1580_run24_eq (box17503_9_gram1580_run32_eq))))

def box17503_9_gram1580 : Tree 11 := .close 36 0xa932a391a2919271a921a28091802130321032a8a098829591a4a293a943905243819271a25172519031215097a895a875a893a851a850a891a47183a94384a1a3814381a0818031
private theorem box17503_9_gram1580_checked : box17503_9_gram1580.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1579_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1580_run (by decide +kernel)

private def box17503_9_gram1581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1579_right.bind (run row17503Orientation.signs 8 0x321032a921a993a821a5a293a94343819271a2517251215097a875a893a891a851a850a891a451a484a354a3a94387a184a1a3814381a0818031))).map Grid.toRows)
private def box17503_9_gram1581_run0 : Option (Grid 11) := box17503_9_gram1581_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1581_run0_eq : (box17503_9_gram1579_right.bind (run row17503Orientation.signs 8 0x321032a921a993a821a5a293a94343819271a2517251215097a875a893a891a851a850a891a451a484a354a3a94387a184a1a3814381a0818031)) = box17503_9_gram1581_run0 := by decide +kernel

private def box17503_9_gram1581_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1581_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a821a5a293a94343819271a2517251215097a875a893a891a851a850a891a451a484a3))).map Grid.toRows)
private def box17503_9_gram1581_run8 : Option (Grid 11) := box17503_9_gram1581_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1581_run8_eq : (box17503_9_gram1581_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a821a5a293a94343819271a2517251215097a875a893a891a851a850a891a451a484a3)) = box17503_9_gram1581_run8 := by decide +kernel

private def box17503_9_gram1581_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1581_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a821a5a293a94343819271a2517251215097a8))).map Grid.toRows)
private def box17503_9_gram1581_run16 : Option (Grid 11) := box17503_9_gram1581_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1581_run16_eq : (box17503_9_gram1581_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a821a5a293a94343819271a2517251215097a8)) = box17503_9_gram1581_run16 := by decide +kernel

private def box17503_9_gram1581_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1581_run16.bind (run row17503Orientation.signs 5 0x321032a921a993a821a5))).map Grid.toRows)
private def box17503_9_gram1581_run24 : Option (Grid 11) := box17503_9_gram1581_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1581_run24_eq : (box17503_9_gram1581_run16.bind (run row17503Orientation.signs 5 0x321032a921a993a821a5)) = box17503_9_gram1581_run24 := by decide +kernel

private theorem box17503_9_gram1581_run : box17503_9_gram1579_right.bind (run row17503Orientation.signs 29 0x321032a921a993a821a5a293a94343819271a2517251215097a875a893a891a851a850a891a451a484a354a3a94387a184a1a3814381a0818031) = box17503_9_gram1581_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x321032a921a993a821a5a293a94343819271a2517251215097a875a893a891a851a850a891a451a484a354a3a94387a184a1a3814381a0818031 box17503_9_gram1581_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x321032a921a993a821a5a293a94343819271a2517251215097a875a893a891a851a850a891a451a484a3 box17503_9_gram1581_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x321032a921a993a821a5a293a94343819271a2517251215097a8 box17503_9_gram1581_run16_eq (box17503_9_gram1581_run24_eq)))

def box17503_9_gram1581 : Tree 11 := .close 29 0x321032a921a993a821a5a293a94343819271a2517251215097a875a893a891a851a850a891a451a484a354a3a94387a184a1a3814381a0818031
private theorem box17503_9_gram1581_checked : box17503_9_gram1581.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1579_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1581_run (by decide +kernel)

def box17503_9_gram1579 : Tree 11 := .split 7 0x93a8a943438184a554a193a851a8 1 8 (161932018082701) box17503_9_gram1580 box17503_9_gram1581
private theorem box17503_9_gram1579_checked : box17503_9_gram1579.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1577_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1579_run box17503_9_gram1579_left_eq box17503_9_gram1579_right_eq box17503_9_gram1580_checked box17503_9_gram1581_checked

def box17503_9_gram1577 : Tree 11 := .split 17 0x9543438193a853a884a554a150a1a371a94191a451a4718387a184a154a1a941a031 8 10 (-60200535394216) box17503_9_gram1578 box17503_9_gram1579
private theorem box17503_9_gram1577_checked : box17503_9_gram1577.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1576_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1577_run box17503_9_gram1577_left_eq box17503_9_gram1577_right_eq box17503_9_gram1578_checked box17503_9_gram1579_checked

private def box17503_9_gram1582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1576_right.bind (run row17503Orientation.signs 8 0x9052504254a14251903195a893a8429691a451a4a943954354a19381438192717251648021508410a31097a875a853a891a851a850a886a791a451a450a4718387a184a154a140a1a081a371a941a031))).map Grid.toRows)
private def box17503_9_gram1582_run0 : Option (Grid 11) := box17503_9_gram1582_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1582_run0_eq : (box17503_9_gram1576_right.bind (run row17503Orientation.signs 8 0x9052504254a14251903195a893a8429691a451a4a943954354a19381438192717251648021508410a31097a875a853a891a851a850a886a791a451a450a4718387a184a154a140a1a081a371a941a031)) = box17503_9_gram1582_run0 := by decide +kernel

private def box17503_9_gram1582_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1582_run0.bind (run row17503Orientation.signs 8 0x9052504254a14251903195a893a8429691a451a4a943954354a19381438192717251648021508410a31097a875a853a891a851a850a886a791a451a450a47183))).map Grid.toRows)
private def box17503_9_gram1582_run8 : Option (Grid 11) := box17503_9_gram1582_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1582_run8_eq : (box17503_9_gram1582_run0.bind (run row17503Orientation.signs 8 0x9052504254a14251903195a893a8429691a451a4a943954354a19381438192717251648021508410a31097a875a853a891a851a850a886a791a451a450a47183)) = box17503_9_gram1582_run8 := by decide +kernel

private def box17503_9_gram1582_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1582_run8.bind (run row17503Orientation.signs 8 0x9052504254a14251903195a893a8429691a451a4a943954354a19381438192717251648021508410a31097a875a853a8))).map Grid.toRows)
private def box17503_9_gram1582_run16 : Option (Grid 11) := box17503_9_gram1582_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1582_run16_eq : (box17503_9_gram1582_run8.bind (run row17503Orientation.signs 8 0x9052504254a14251903195a893a8429691a451a4a943954354a19381438192717251648021508410a31097a875a853a8)) = box17503_9_gram1582_run16 := by decide +kernel

private def box17503_9_gram1582_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1582_run16.bind (run row17503Orientation.signs 8 0x9052504254a14251903195a893a8429691a451a4a943954354a1938143819271))).map Grid.toRows)
private def box17503_9_gram1582_run24 : Option (Grid 11) := box17503_9_gram1582_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1582_run24_eq : (box17503_9_gram1582_run16.bind (run row17503Orientation.signs 8 0x9052504254a14251903195a893a8429691a451a4a943954354a1938143819271)) = box17503_9_gram1582_run24 := by decide +kernel

private def box17503_9_gram1582_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1582_run24.bind (run row17503Orientation.signs 8 0x9052504254a14251903195a893a84296))).map Grid.toRows)
private def box17503_9_gram1582_run32 : Option (Grid 11) := box17503_9_gram1582_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1582_run32_eq : (box17503_9_gram1582_run24.bind (run row17503Orientation.signs 8 0x9052504254a14251903195a893a84296)) = box17503_9_gram1582_run32 := by decide +kernel

private theorem box17503_9_gram1582_run : box17503_9_gram1576_right.bind (run row17503Orientation.signs 40 0x9052504254a14251903195a893a8429691a451a4a943954354a19381438192717251648021508410a31097a875a853a891a851a850a886a791a451a450a4718387a184a154a140a1a081a371a941a031) = box17503_9_gram1582_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x9052504254a14251903195a893a8429691a451a4a943954354a19381438192717251648021508410a31097a875a853a891a851a850a886a791a451a450a4718387a184a154a140a1a081a371a941a031 box17503_9_gram1582_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x9052504254a14251903195a893a8429691a451a4a943954354a19381438192717251648021508410a31097a875a853a891a851a850a886a791a451a450a47183 box17503_9_gram1582_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x9052504254a14251903195a893a8429691a451a4a943954354a19381438192717251648021508410a31097a875a853a8 box17503_9_gram1582_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x9052504254a14251903195a893a8429691a451a4a943954354a1938143819271 box17503_9_gram1582_run24_eq (box17503_9_gram1582_run32_eq))))

def box17503_9_gram1582 : Tree 11 := .close 40 0x9052504254a14251903195a893a8429691a451a4a943954354a19381438192717251648021508410a31097a875a853a891a851a850a886a791a451a450a4718387a184a154a140a1a081a371a941a031
private theorem box17503_9_gram1582_checked : box17503_9_gram1582.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1576_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1582_run (by decide +kernel)

def box17503_9_gram1576 : Tree 11 := .split 4 0x51a45198a0818031 1 10 (185942216481569) box17503_9_gram1577 box17503_9_gram1582
private theorem box17503_9_gram1576_checked : box17503_9_gram1576.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1575_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1576_run box17503_9_gram1576_left_eq box17503_9_gram1576_right_eq box17503_9_gram1577_checked box17503_9_gram1582_checked

private def box17503_9_gram1583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1575_right.bind (run row17503Orientation.signs 8 0x108551a454a354a143919381a31053a891a851a8a081))).map Grid.toRows)
private def box17503_9_gram1583_run0 : Option (Grid 11) := box17503_9_gram1583_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1583_run0_eq : (box17503_9_gram1575_right.bind (run row17503Orientation.signs 8 0x108551a454a354a143919381a31053a891a851a8a081)) = box17503_9_gram1583_run0 := by decide +kernel

private def box17503_9_gram1583_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1583_run0.bind (run row17503Orientation.signs 3 0x108551a454a3))).map Grid.toRows)
private def box17503_9_gram1583_run8 : Option (Grid 11) := box17503_9_gram1583_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1583_run8_eq : (box17503_9_gram1583_run0.bind (run row17503Orientation.signs 3 0x108551a454a3)) = box17503_9_gram1583_run8 := by decide +kernel

private theorem box17503_9_gram1583_run : box17503_9_gram1575_right.bind (run row17503Orientation.signs 11 0x108551a454a354a143919381a31053a891a851a8a081) = box17503_9_gram1583_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x108551a454a354a143919381a31053a891a851a8a081 box17503_9_gram1583_run0_eq (box17503_9_gram1583_run8_eq)

def box17503_9_gram1583 : Tree 11 := .close 11 0x108551a454a354a143919381a31053a891a851a8a081
private theorem box17503_9_gram1583_checked : box17503_9_gram1583.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1575_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1583_run (by decide +kernel)

def box17503_9_gram1575 : Tree 11 := .split 0 0x0 1 8 (174126806918569) box17503_9_gram1576 box17503_9_gram1583
private theorem box17503_9_gram1575_checked : box17503_9_gram1575.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1573_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1575_run box17503_9_gram1575_left_eq box17503_9_gram1575_right_eq box17503_9_gram1576_checked box17503_9_gram1583_checked

def box17503_9_gram1573 : Tree 11 := .split 4 0x91a4a94191a8a371 8 10 (-72774703502951) box17503_9_gram1574 box17503_9_gram1575
theorem box17503_9_gram1573_checked : box17503_9_gram1573.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1531_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1573_run box17503_9_gram1573_left_eq box17503_9_gram1573_right_eq box17503_9_gram1574_checked box17503_9_gram1575_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
