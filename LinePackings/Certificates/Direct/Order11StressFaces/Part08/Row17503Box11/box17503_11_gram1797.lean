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
private def box17503_11_gram1797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1796_left.bind (run row17503Orientation.signs 4 0x91a451a4a94191a8))).map Grid.toRows)
private def box17503_11_gram1797_run0 : Option (Grid 11) := box17503_11_gram1797_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1797_run0_eq : (box17503_11_gram1796_left.bind (run row17503Orientation.signs 4 0x91a451a4a94191a8)) = box17503_11_gram1797_run0 := by decide +kernel

private theorem box17503_11_gram1797_run : box17503_11_gram1796_left.bind (run row17503Orientation.signs 4 0x91a451a4a94191a8) = box17503_11_gram1797_run0 :=
  box17503_11_gram1797_run0_eq

private def box17503_11_gram1797_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1797_run0 0 0 1 8 (175158244879040) false).map Grid.toRows)
private def box17503_11_gram1797_left : Option (Grid 11) := box17503_11_gram1797_leftRows.map Grid.ofRows
private theorem box17503_11_gram1797_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1797_run0 0 0 1 8 (175158244879040) false = box17503_11_gram1797_left := by decide +kernel

private def box17503_11_gram1797_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1797_run0 0 0 1 8 (175158244879040) true).map Grid.toRows)
private def box17503_11_gram1797_right : Option (Grid 11) := box17503_11_gram1797_rightRows.map Grid.ofRows
private theorem box17503_11_gram1797_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1797_run0 0 0 1 8 (175158244879040) true = box17503_11_gram1797_right := by decide +kernel

private def box17503_11_gram1798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1797_left.bind (run row17503Orientation.signs 5 0x903151989381a0818031))).map Grid.toRows)
private def box17503_11_gram1798_run0 : Option (Grid 11) := box17503_11_gram1798_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1798_run0_eq : (box17503_11_gram1797_left.bind (run row17503Orientation.signs 5 0x903151989381a0818031)) = box17503_11_gram1798_run0 := by decide +kernel

private theorem box17503_11_gram1798_run : box17503_11_gram1797_left.bind (run row17503Orientation.signs 5 0x903151989381a0818031) = box17503_11_gram1798_run0 :=
  box17503_11_gram1798_run0_eq

private def box17503_11_gram1798_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1798_run0 0 0 1 10 (161947168607978) false).map Grid.toRows)
private def box17503_11_gram1798_left : Option (Grid 11) := box17503_11_gram1798_leftRows.map Grid.ofRows
private theorem box17503_11_gram1798_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1798_run0 0 0 1 10 (161947168607978) false = box17503_11_gram1798_left := by decide +kernel

private def box17503_11_gram1798_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1798_run0 0 0 1 10 (161947168607978) true).map Grid.toRows)
private def box17503_11_gram1798_right : Option (Grid 11) := box17503_11_gram1798_rightRows.map Grid.ofRows
private theorem box17503_11_gram1798_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1798_run0 0 0 1 10 (161947168607978) true = box17503_11_gram1798_right := by decide +kernel

private def box17503_11_gram1799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1798_left.bind (run row17503Orientation.signs 8 0x504354a153a84381a37151a4718387a184a154a140a1a031))).map Grid.toRows)
private def box17503_11_gram1799_run0 : Option (Grid 11) := box17503_11_gram1799_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1799_run0_eq : (box17503_11_gram1798_left.bind (run row17503Orientation.signs 8 0x504354a153a84381a37151a4718387a184a154a140a1a031)) = box17503_11_gram1799_run0 := by decide +kernel

private def box17503_11_gram1799_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1799_run0.bind (run row17503Orientation.signs 4 0x504354a153a84381))).map Grid.toRows)
private def box17503_11_gram1799_run8 : Option (Grid 11) := box17503_11_gram1799_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1799_run8_eq : (box17503_11_gram1799_run0.bind (run row17503Orientation.signs 4 0x504354a153a84381)) = box17503_11_gram1799_run8 := by decide +kernel

private theorem box17503_11_gram1799_run : box17503_11_gram1798_left.bind (run row17503Orientation.signs 12 0x504354a153a84381a37151a4718387a184a154a140a1a031) = box17503_11_gram1799_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x504354a153a84381a37151a4718387a184a154a140a1a031 box17503_11_gram1799_run0_eq (box17503_11_gram1799_run8_eq)

private def box17503_11_gram1799_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1799_run8 0 0 8 10 (-87089276379344) false).map Grid.toRows)
private def box17503_11_gram1799_left : Option (Grid 11) := box17503_11_gram1799_leftRows.map Grid.ofRows
private theorem box17503_11_gram1799_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1799_run8 0 0 8 10 (-87089276379344) false = box17503_11_gram1799_left := by decide +kernel

private def box17503_11_gram1799_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1799_run8 0 0 8 10 (-87089276379344) true).map Grid.toRows)
private def box17503_11_gram1799_right : Option (Grid 11) := box17503_11_gram1799_rightRows.map Grid.ofRows
private theorem box17503_11_gram1799_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1799_run8 0 0 8 10 (-87089276379344) true = box17503_11_gram1799_right := by decide +kernel

private def box17503_11_gram1800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1799_left.bind (run row17503Orientation.signs 8 0x619464a995a8a94191a495a3a94191a8))).map Grid.toRows)
private def box17503_11_gram1800_run0 : Option (Grid 11) := box17503_11_gram1800_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1800_run0_eq : (box17503_11_gram1799_left.bind (run row17503Orientation.signs 8 0x619464a995a8a94191a495a3a94191a8)) = box17503_11_gram1800_run0 := by decide +kernel

private theorem box17503_11_gram1800_run : box17503_11_gram1799_left.bind (run row17503Orientation.signs 8 0x619464a995a8a94191a495a3a94191a8) = box17503_11_gram1800_run0 :=
  box17503_11_gram1800_run0_eq

private def box17503_11_gram1800_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1800_run0 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram1800_left : Option (Grid 11) := box17503_11_gram1800_leftRows.map Grid.ofRows
private theorem box17503_11_gram1800_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1800_run0 0 0 1 8 (163049309957412) false = box17503_11_gram1800_left := by decide +kernel

private def box17503_11_gram1800_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1800_run0 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram1800_right : Option (Grid 11) := box17503_11_gram1800_rightRows.map Grid.ofRows
private theorem box17503_11_gram1800_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1800_run0 0 0 1 8 (163049309957412) true = box17503_11_gram1800_right := by decide +kernel

private def box17503_11_gram1801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1800_left.bind (run row17503Orientation.signs 8 0x321032a8219782a5a28591a4976292a1a2717261a2517251a94191808240213061203210429691a46194325482a3924390526052405292a190812130321050984296905292a1a25142516480213032103295608454a3605275a192a143818671a251215075a853a861a850a85198718387a184a18491a3819381a0818031))).map Grid.toRows)
private def box17503_11_gram1801_run0 : Option (Grid 11) := box17503_11_gram1801_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1801_run0_eq : (box17503_11_gram1800_left.bind (run row17503Orientation.signs 8 0x321032a8219782a5a28591a4976292a1a2717261a2517251a94191808240213061203210429691a46194325482a3924390526052405292a190812130321050984296905292a1a25142516480213032103295608454a3605275a192a143818671a251215075a853a861a850a85198718387a184a18491a3819381a0818031)) = box17503_11_gram1801_run0 := by decide +kernel

private def box17503_11_gram1801_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1801_run0.bind (run row17503Orientation.signs 8 0x321032a8219782a5a28591a4976292a1a2717261a2517251a94191808240213061203210429691a46194325482a3924390526052405292a190812130321050984296905292a1a25142516480213032103295608454a3605275a192a143818671a251215075a853a861a850a85198))).map Grid.toRows)
private def box17503_11_gram1801_run8 : Option (Grid 11) := box17503_11_gram1801_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1801_run8_eq : (box17503_11_gram1801_run0.bind (run row17503Orientation.signs 8 0x321032a8219782a5a28591a4976292a1a2717261a2517251a94191808240213061203210429691a46194325482a3924390526052405292a190812130321050984296905292a1a25142516480213032103295608454a3605275a192a143818671a251215075a853a861a850a85198)) = box17503_11_gram1801_run8 := by decide +kernel

private def box17503_11_gram1801_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1801_run8.bind (run row17503Orientation.signs 8 0x321032a8219782a5a28591a4976292a1a2717261a2517251a94191808240213061203210429691a46194325482a3924390526052405292a190812130321050984296905292a1a25142516480213032103295608454a3605275a192a14381))).map Grid.toRows)
private def box17503_11_gram1801_run16 : Option (Grid 11) := box17503_11_gram1801_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1801_run16_eq : (box17503_11_gram1801_run8.bind (run row17503Orientation.signs 8 0x321032a8219782a5a28591a4976292a1a2717261a2517251a94191808240213061203210429691a46194325482a3924390526052405292a190812130321050984296905292a1a25142516480213032103295608454a3605275a192a14381)) = box17503_11_gram1801_run16 := by decide +kernel

private def box17503_11_gram1801_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1801_run16.bind (run row17503Orientation.signs 8 0x321032a8219782a5a28591a4976292a1a2717261a2517251a94191808240213061203210429691a46194325482a3924390526052405292a190812130321050984296905292a1a251425164802130))).map Grid.toRows)
private def box17503_11_gram1801_run24 : Option (Grid 11) := box17503_11_gram1801_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1801_run24_eq : (box17503_11_gram1801_run16.bind (run row17503Orientation.signs 8 0x321032a8219782a5a28591a4976292a1a2717261a2517251a94191808240213061203210429691a46194325482a3924390526052405292a190812130321050984296905292a1a251425164802130)) = box17503_11_gram1801_run24 := by decide +kernel

private def box17503_11_gram1801_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1801_run24.bind (run row17503Orientation.signs 8 0x321032a8219782a5a28591a4976292a1a2717261a2517251a94191808240213061203210429691a46194325482a3924390526052405292a1908121303210))).map Grid.toRows)
private def box17503_11_gram1801_run32 : Option (Grid 11) := box17503_11_gram1801_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1801_run32_eq : (box17503_11_gram1801_run24.bind (run row17503Orientation.signs 8 0x321032a8219782a5a28591a4976292a1a2717261a2517251a94191808240213061203210429691a46194325482a3924390526052405292a1908121303210)) = box17503_11_gram1801_run32 := by decide +kernel

private def box17503_11_gram1801_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1801_run32.bind (run row17503Orientation.signs 8 0x321032a8219782a5a28591a4976292a1a2717261a2517251a94191808240213061203210429691a46194325482a3))).map Grid.toRows)
private def box17503_11_gram1801_run40 : Option (Grid 11) := box17503_11_gram1801_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1801_run40_eq : (box17503_11_gram1801_run32.bind (run row17503Orientation.signs 8 0x321032a8219782a5a28591a4976292a1a2717261a2517251a94191808240213061203210429691a46194325482a3)) = box17503_11_gram1801_run40 := by decide +kernel

private def box17503_11_gram1801_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1801_run40.bind (run row17503Orientation.signs 8 0x321032a8219782a5a28591a4976292a1a2717261a2517251a94191808240))).map Grid.toRows)
private def box17503_11_gram1801_run48 : Option (Grid 11) := box17503_11_gram1801_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1801_run48_eq : (box17503_11_gram1801_run40.bind (run row17503Orientation.signs 8 0x321032a8219782a5a28591a4976292a1a2717261a2517251a94191808240)) = box17503_11_gram1801_run48 := by decide +kernel

private def box17503_11_gram1801_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1801_run48.bind (run row17503Orientation.signs 7 0x321032a8219782a5a28591a49762))).map Grid.toRows)
private def box17503_11_gram1801_run56 : Option (Grid 11) := box17503_11_gram1801_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1801_run56_eq : (box17503_11_gram1801_run48.bind (run row17503Orientation.signs 7 0x321032a8219782a5a28591a49762)) = box17503_11_gram1801_run56 := by decide +kernel

private theorem box17503_11_gram1801_run : box17503_11_gram1800_left.bind (run row17503Orientation.signs 63 0x321032a8219782a5a28591a4976292a1a2717261a2517251a94191808240213061203210429691a46194325482a3924390526052405292a190812130321050984296905292a1a25142516480213032103295608454a3605275a192a143818671a251215075a853a861a850a85198718387a184a18491a3819381a0818031) = box17503_11_gram1801_run56 :=
  run_from_eq row17503Orientation.signs 8 55 0x321032a8219782a5a28591a4976292a1a2717261a2517251a94191808240213061203210429691a46194325482a3924390526052405292a190812130321050984296905292a1a25142516480213032103295608454a3605275a192a143818671a251215075a853a861a850a85198718387a184a18491a3819381a0818031 box17503_11_gram1801_run0_eq (run_from_eq row17503Orientation.signs 8 47 0x321032a8219782a5a28591a4976292a1a2717261a2517251a94191808240213061203210429691a46194325482a3924390526052405292a190812130321050984296905292a1a25142516480213032103295608454a3605275a192a143818671a251215075a853a861a850a85198 box17503_11_gram1801_run8_eq (run_from_eq row17503Orientation.signs 8 39 0x321032a8219782a5a28591a4976292a1a2717261a2517251a94191808240213061203210429691a46194325482a3924390526052405292a190812130321050984296905292a1a25142516480213032103295608454a3605275a192a14381 box17503_11_gram1801_run16_eq (run_from_eq row17503Orientation.signs 8 31 0x321032a8219782a5a28591a4976292a1a2717261a2517251a94191808240213061203210429691a46194325482a3924390526052405292a190812130321050984296905292a1a251425164802130 box17503_11_gram1801_run24_eq (run_from_eq row17503Orientation.signs 8 23 0x321032a8219782a5a28591a4976292a1a2717261a2517251a94191808240213061203210429691a46194325482a3924390526052405292a1908121303210 box17503_11_gram1801_run32_eq (run_from_eq row17503Orientation.signs 8 15 0x321032a8219782a5a28591a4976292a1a2717261a2517251a94191808240213061203210429691a46194325482a3 box17503_11_gram1801_run40_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a8219782a5a28591a4976292a1a2717261a2517251a94191808240 box17503_11_gram1801_run48_eq (box17503_11_gram1801_run56_eq)))))))

def box17503_11_gram1801 : Tree 11 := .close 63 0x321032a8219782a5a28591a4976292a1a2717261a2517251a94191808240213061203210429691a46194325482a3924390526052405292a190812130321050984296905292a1a25142516480213032103295608454a3605275a192a143818671a251215075a853a861a850a85198718387a184a18491a3819381a0818031
private theorem box17503_11_gram1801_checked : box17503_11_gram1801.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1800_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1801_run (by decide +kernel)

private def box17503_11_gram1802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1800_right.bind (run row17503Orientation.signs 8 0x90626052607165986194608492a3849193819081a2516480215095a891a861a851a850a886a77083605287a184a170a150a18491a981a381a0818031))).map Grid.toRows)
private def box17503_11_gram1802_run0 : Option (Grid 11) := box17503_11_gram1802_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1802_run0_eq : (box17503_11_gram1800_right.bind (run row17503Orientation.signs 8 0x90626052607165986194608492a3849193819081a2516480215095a891a861a851a850a886a77083605287a184a170a150a18491a981a381a0818031)) = box17503_11_gram1802_run0 := by decide +kernel

private def box17503_11_gram1802_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1802_run0.bind (run row17503Orientation.signs 8 0x90626052607165986194608492a3849193819081a2516480215095a891a861a851a850a886a77083605287a1))).map Grid.toRows)
private def box17503_11_gram1802_run8 : Option (Grid 11) := box17503_11_gram1802_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1802_run8_eq : (box17503_11_gram1802_run0.bind (run row17503Orientation.signs 8 0x90626052607165986194608492a3849193819081a2516480215095a891a861a851a850a886a77083605287a1)) = box17503_11_gram1802_run8 := by decide +kernel

private def box17503_11_gram1802_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1802_run8.bind (run row17503Orientation.signs 8 0x90626052607165986194608492a3849193819081a2516480215095a8))).map Grid.toRows)
private def box17503_11_gram1802_run16 : Option (Grid 11) := box17503_11_gram1802_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1802_run16_eq : (box17503_11_gram1802_run8.bind (run row17503Orientation.signs 8 0x90626052607165986194608492a3849193819081a2516480215095a8)) = box17503_11_gram1802_run16 := by decide +kernel

private def box17503_11_gram1802_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1802_run16.bind (run row17503Orientation.signs 6 0x906260526071659861946084))).map Grid.toRows)
private def box17503_11_gram1802_run24 : Option (Grid 11) := box17503_11_gram1802_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1802_run24_eq : (box17503_11_gram1802_run16.bind (run row17503Orientation.signs 6 0x906260526071659861946084)) = box17503_11_gram1802_run24 := by decide +kernel

private theorem box17503_11_gram1802_run : box17503_11_gram1800_right.bind (run row17503Orientation.signs 30 0x90626052607165986194608492a3849193819081a2516480215095a891a861a851a850a886a77083605287a184a170a150a18491a981a381a0818031) = box17503_11_gram1802_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x90626052607165986194608492a3849193819081a2516480215095a891a861a851a850a886a77083605287a184a170a150a18491a981a381a0818031 box17503_11_gram1802_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x90626052607165986194608492a3849193819081a2516480215095a891a861a851a850a886a77083605287a1 box17503_11_gram1802_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x90626052607165986194608492a3849193819081a2516480215095a8 box17503_11_gram1802_run16_eq (box17503_11_gram1802_run24_eq)))

def box17503_11_gram1802 : Tree 11 := .close 30 0x90626052607165986194608492a3849193819081a2516480215095a891a861a851a850a886a77083605287a184a170a150a18491a981a381a0818031
private theorem box17503_11_gram1802_checked : box17503_11_gram1802.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1800_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1802_run (by decide +kernel)

def box17503_11_gram1800 : Tree 11 := .split 8 0x619464a995a8a94191a495a3a94191a8 1 8 (163049309957412) box17503_11_gram1801 box17503_11_gram1802
private theorem box17503_11_gram1800_checked : box17503_11_gram1800.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1799_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1800_run box17503_11_gram1800_left_eq box17503_11_gram1800_right_eq box17503_11_gram1801_checked box17503_11_gram1802_checked

private def box17503_11_gram1803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1799_right.bind (run row17503Orientation.signs 4 0x954354a191a851a8))).map Grid.toRows)
private def box17503_11_gram1803_run0 : Option (Grid 11) := box17503_11_gram1803_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1803_run0_eq : (box17503_11_gram1799_right.bind (run row17503Orientation.signs 4 0x954354a191a851a8)) = box17503_11_gram1803_run0 := by decide +kernel

private theorem box17503_11_gram1803_run : box17503_11_gram1799_right.bind (run row17503Orientation.signs 4 0x954354a191a851a8) = box17503_11_gram1803_run0 :=
  box17503_11_gram1803_run0_eq

private def box17503_11_gram1803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1803_run0 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram1803_left : Option (Grid 11) := box17503_11_gram1803_leftRows.map Grid.ofRows
private theorem box17503_11_gram1803_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1803_run0 0 0 1 8 (163049309957412) false = box17503_11_gram1803_left := by decide +kernel

private def box17503_11_gram1803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1803_run0 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram1803_right : Option (Grid 11) := box17503_11_gram1803_rightRows.map Grid.ofRows
private theorem box17503_11_gram1803_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1803_run0 0 0 1 8 (163049309957412) true = box17503_11_gram1803_right := by decide +kernel

private def box17503_11_gram1804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1803_left.bind (run row17503Orientation.signs 8 0x51a454a18491215091a451a4a943605251a850a8a3814381a0818031))).map Grid.toRows)
private def box17503_11_gram1804_run0 : Option (Grid 11) := box17503_11_gram1804_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1804_run0_eq : (box17503_11_gram1803_left.bind (run row17503Orientation.signs 8 0x51a454a18491215091a451a4a943605251a850a8a3814381a0818031)) = box17503_11_gram1804_run0 := by decide +kernel

private def box17503_11_gram1804_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1804_run0.bind (run row17503Orientation.signs 6 0x51a454a18491215091a451a4))).map Grid.toRows)
private def box17503_11_gram1804_run8 : Option (Grid 11) := box17503_11_gram1804_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1804_run8_eq : (box17503_11_gram1804_run0.bind (run row17503Orientation.signs 6 0x51a454a18491215091a451a4)) = box17503_11_gram1804_run8 := by decide +kernel

private theorem box17503_11_gram1804_run : box17503_11_gram1803_left.bind (run row17503Orientation.signs 14 0x51a454a18491215091a451a4a943605251a850a8a3814381a0818031) = box17503_11_gram1804_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x51a454a18491215091a451a4a943605251a850a8a3814381a0818031 box17503_11_gram1804_run0_eq (box17503_11_gram1804_run8_eq)

private def box17503_11_gram1804_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1804_run8 0 0 1 10 (155709010922258) false).map Grid.toRows)
private def box17503_11_gram1804_left : Option (Grid 11) := box17503_11_gram1804_leftRows.map Grid.ofRows
private theorem box17503_11_gram1804_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1804_run8 0 0 1 10 (155709010922258) false = box17503_11_gram1804_left := by decide +kernel

private def box17503_11_gram1804_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1804_run8 0 0 1 10 (155709010922258) true).map Grid.toRows)
private def box17503_11_gram1804_right : Option (Grid 11) := box17503_11_gram1804_rightRows.map Grid.ofRows
private theorem box17503_11_gram1804_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1804_run8 0 0 1 10 (155709010922258) true = box17503_11_gram1804_right := by decide +kernel

private def box17503_11_gram1805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1804_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a941a2809180829591a4a943905292a1908121a095a893a8a28591a4a9439381438182a091a484a1a381a081a251a941))).map Grid.toRows)
private def box17503_11_gram1805_run0 : Option (Grid 11) := box17503_11_gram1805_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1805_run0_eq : (box17503_11_gram1804_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a941a2809180829591a4a943905292a1908121a095a893a8a28591a4a9439381438182a091a484a1a381a081a251a941)) = box17503_11_gram1805_run0 := by decide +kernel

private def box17503_11_gram1805_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1805_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a941a2809180829591a4a943905292a1908121a095a893a8a28591a4a9439381))).map Grid.toRows)
private def box17503_11_gram1805_run8 : Option (Grid 11) := box17503_11_gram1805_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1805_run8_eq : (box17503_11_gram1805_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a941a2809180829591a4a943905292a1908121a095a893a8a28591a4a9439381)) = box17503_11_gram1805_run8 := by decide +kernel

private def box17503_11_gram1805_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1805_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a941a2809180829591a4a943905292a1))).map Grid.toRows)
private def box17503_11_gram1805_run16 : Option (Grid 11) := box17503_11_gram1805_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1805_run16_eq : (box17503_11_gram1805_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a941a2809180829591a4a943905292a1)) = box17503_11_gram1805_run16 := by decide +kernel

private def box17503_11_gram1805_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1805_run16.bind (run row17503Orientation.signs 6 0x312032a921a993a8a28591a4))).map Grid.toRows)
private def box17503_11_gram1805_run24 : Option (Grid 11) := box17503_11_gram1805_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1805_run24_eq : (box17503_11_gram1805_run16.bind (run row17503Orientation.signs 6 0x312032a921a993a8a28591a4)) = box17503_11_gram1805_run24 := by decide +kernel

private theorem box17503_11_gram1805_run : box17503_11_gram1804_left.bind (run row17503Orientation.signs 30 0x312032a921a993a8a28591a4a941a2809180829591a4a943905292a1908121a095a893a8a28591a4a9439381438182a091a484a1a381a081a251a941) = box17503_11_gram1805_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x312032a921a993a8a28591a4a941a2809180829591a4a943905292a1908121a095a893a8a28591a4a9439381438182a091a484a1a381a081a251a941 box17503_11_gram1805_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x312032a921a993a8a28591a4a941a2809180829591a4a943905292a1908121a095a893a8a28591a4a9439381 box17503_11_gram1805_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x312032a921a993a8a28591a4a941a2809180829591a4a943905292a1 box17503_11_gram1805_run16_eq (box17503_11_gram1805_run24_eq)))

def box17503_11_gram1805 : Tree 11 := .close 30 0x312032a921a993a8a28591a4a941a2809180829591a4a943905292a1908121a095a893a8a28591a4a9439381438182a091a484a1a381a081a251a941
private theorem box17503_11_gram1805_checked : box17503_11_gram1805.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1804_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1805_run (by decide +kernel)

private def box17503_11_gram1806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1804_right.bind (run row17503Orientation.signs 8 0x428082404230842082a932a842968295a2854253a943924354a164808240324095a893a886a7a697429682a56084a943605292a1978193814381a2514251a9416480215053a891a851a850a886a791a451a487a184a154a140a1a381a081a941))).map Grid.toRows)
private def box17503_11_gram1806_run0 : Option (Grid 11) := box17503_11_gram1806_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1806_run0_eq : (box17503_11_gram1804_right.bind (run row17503Orientation.signs 8 0x428082404230842082a932a842968295a2854253a943924354a164808240324095a893a886a7a697429682a56084a943605292a1978193814381a2514251a9416480215053a891a851a850a886a791a451a487a184a154a140a1a381a081a941)) = box17503_11_gram1806_run0 := by decide +kernel

private def box17503_11_gram1806_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1806_run0.bind (run row17503Orientation.signs 8 0x428082404230842082a932a842968295a2854253a943924354a164808240324095a893a886a7a697429682a56084a943605292a1978193814381a2514251a9416480215053a891a851a850a886a791a4))).map Grid.toRows)
private def box17503_11_gram1806_run8 : Option (Grid 11) := box17503_11_gram1806_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1806_run8_eq : (box17503_11_gram1806_run0.bind (run row17503Orientation.signs 8 0x428082404230842082a932a842968295a2854253a943924354a164808240324095a893a886a7a697429682a56084a943605292a1978193814381a2514251a9416480215053a891a851a850a886a791a4)) = box17503_11_gram1806_run8 := by decide +kernel

private def box17503_11_gram1806_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1806_run8.bind (run row17503Orientation.signs 8 0x428082404230842082a932a842968295a2854253a943924354a164808240324095a893a886a7a697429682a56084a943605292a1978193814381a2514251a941))).map Grid.toRows)
private def box17503_11_gram1806_run16 : Option (Grid 11) := box17503_11_gram1806_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1806_run16_eq : (box17503_11_gram1806_run8.bind (run row17503Orientation.signs 8 0x428082404230842082a932a842968295a2854253a943924354a164808240324095a893a886a7a697429682a56084a943605292a1978193814381a2514251a941)) = box17503_11_gram1806_run16 := by decide +kernel

private def box17503_11_gram1806_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1806_run16.bind (run row17503Orientation.signs 8 0x428082404230842082a932a842968295a2854253a943924354a164808240324095a893a886a7a697429682a56084a943))).map Grid.toRows)
private def box17503_11_gram1806_run24 : Option (Grid 11) := box17503_11_gram1806_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1806_run24_eq : (box17503_11_gram1806_run16.bind (run row17503Orientation.signs 8 0x428082404230842082a932a842968295a2854253a943924354a164808240324095a893a886a7a697429682a56084a943)) = box17503_11_gram1806_run24 := by decide +kernel

private def box17503_11_gram1806_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1806_run24.bind (run row17503Orientation.signs 8 0x428082404230842082a932a842968295a2854253a943924354a1648082403240))).map Grid.toRows)
private def box17503_11_gram1806_run32 : Option (Grid 11) := box17503_11_gram1806_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1806_run32_eq : (box17503_11_gram1806_run24.bind (run row17503Orientation.signs 8 0x428082404230842082a932a842968295a2854253a943924354a1648082403240)) = box17503_11_gram1806_run32 := by decide +kernel

private def box17503_11_gram1806_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1806_run32.bind (run row17503Orientation.signs 8 0x428082404230842082a932a842968295))).map Grid.toRows)
private def box17503_11_gram1806_run40 : Option (Grid 11) := box17503_11_gram1806_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1806_run40_eq : (box17503_11_gram1806_run32.bind (run row17503Orientation.signs 8 0x428082404230842082a932a842968295)) = box17503_11_gram1806_run40 := by decide +kernel

private theorem box17503_11_gram1806_run : box17503_11_gram1804_right.bind (run row17503Orientation.signs 48 0x428082404230842082a932a842968295a2854253a943924354a164808240324095a893a886a7a697429682a56084a943605292a1978193814381a2514251a9416480215053a891a851a850a886a791a451a487a184a154a140a1a381a081a941) = box17503_11_gram1806_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x428082404230842082a932a842968295a2854253a943924354a164808240324095a893a886a7a697429682a56084a943605292a1978193814381a2514251a9416480215053a891a851a850a886a791a451a487a184a154a140a1a381a081a941 box17503_11_gram1806_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x428082404230842082a932a842968295a2854253a943924354a164808240324095a893a886a7a697429682a56084a943605292a1978193814381a2514251a9416480215053a891a851a850a886a791a4 box17503_11_gram1806_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x428082404230842082a932a842968295a2854253a943924354a164808240324095a893a886a7a697429682a56084a943605292a1978193814381a2514251a941 box17503_11_gram1806_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x428082404230842082a932a842968295a2854253a943924354a164808240324095a893a886a7a697429682a56084a943 box17503_11_gram1806_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x428082404230842082a932a842968295a2854253a943924354a1648082403240 box17503_11_gram1806_run32_eq (box17503_11_gram1806_run40_eq)))))

def box17503_11_gram1806 : Tree 11 := .close 48 0x428082404230842082a932a842968295a2854253a943924354a164808240324095a893a886a7a697429682a56084a943605292a1978193814381a2514251a9416480215053a891a851a850a886a791a451a487a184a154a140a1a381a081a941
private theorem box17503_11_gram1806_checked : box17503_11_gram1806.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1804_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1806_run (by decide +kernel)

def box17503_11_gram1804 : Tree 11 := .split 14 0x51a454a18491215091a451a4a943605251a850a8a3814381a0818031 1 10 (155709010922258) box17503_11_gram1805 box17503_11_gram1806
private theorem box17503_11_gram1804_checked : box17503_11_gram1804.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1803_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1804_run box17503_11_gram1804_left_eq box17503_11_gram1804_right_eq box17503_11_gram1805_checked box17503_11_gram1806_checked

private def box17503_11_gram1807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1803_right.bind (run row17503Orientation.signs 8 0x312032a82194429392a142a1a2512130321032a8429682a58295a28592a14351a2516480213095a886a7a6978295329592a39381a251a9412150321097a895a891a451a460524251a941215053a891a851a850a891a4a94387a184a1a3814381a08184318031))).map Grid.toRows)
private def box17503_11_gram1807_run0 : Option (Grid 11) := box17503_11_gram1807_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1807_run0_eq : (box17503_11_gram1803_right.bind (run row17503Orientation.signs 8 0x312032a82194429392a142a1a2512130321032a8429682a58295a28592a14351a2516480213095a886a7a6978295329592a39381a251a9412150321097a895a891a451a460524251a941215053a891a851a850a891a4a94387a184a1a3814381a08184318031)) = box17503_11_gram1807_run0 := by decide +kernel

private def box17503_11_gram1807_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1807_run0.bind (run row17503Orientation.signs 8 0x312032a82194429392a142a1a2512130321032a8429682a58295a28592a14351a2516480213095a886a7a6978295329592a39381a251a9412150321097a895a891a451a460524251a941215053a891a851a850a891a4))).map Grid.toRows)
private def box17503_11_gram1807_run8 : Option (Grid 11) := box17503_11_gram1807_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1807_run8_eq : (box17503_11_gram1807_run0.bind (run row17503Orientation.signs 8 0x312032a82194429392a142a1a2512130321032a8429682a58295a28592a14351a2516480213095a886a7a6978295329592a39381a251a9412150321097a895a891a451a460524251a941215053a891a851a850a891a4)) = box17503_11_gram1807_run8 := by decide +kernel

private def box17503_11_gram1807_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1807_run8.bind (run row17503Orientation.signs 8 0x312032a82194429392a142a1a2512130321032a8429682a58295a28592a14351a2516480213095a886a7a6978295329592a39381a251a9412150321097a895a891a451a46052))).map Grid.toRows)
private def box17503_11_gram1807_run16 : Option (Grid 11) := box17503_11_gram1807_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1807_run16_eq : (box17503_11_gram1807_run8.bind (run row17503Orientation.signs 8 0x312032a82194429392a142a1a2512130321032a8429682a58295a28592a14351a2516480213095a886a7a6978295329592a39381a251a9412150321097a895a891a451a46052)) = box17503_11_gram1807_run16 := by decide +kernel

private def box17503_11_gram1807_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1807_run16.bind (run row17503Orientation.signs 8 0x312032a82194429392a142a1a2512130321032a8429682a58295a28592a14351a2516480213095a886a7a6978295329592a39381a251))).map Grid.toRows)
private def box17503_11_gram1807_run24 : Option (Grid 11) := box17503_11_gram1807_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1807_run24_eq : (box17503_11_gram1807_run16.bind (run row17503Orientation.signs 8 0x312032a82194429392a142a1a2512130321032a8429682a58295a28592a14351a2516480213095a886a7a6978295329592a39381a251)) = box17503_11_gram1807_run24 := by decide +kernel

private def box17503_11_gram1807_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1807_run24.bind (run row17503Orientation.signs 8 0x312032a82194429392a142a1a2512130321032a8429682a58295a28592a14351a25164802130))).map Grid.toRows)
private def box17503_11_gram1807_run32 : Option (Grid 11) := box17503_11_gram1807_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1807_run32_eq : (box17503_11_gram1807_run24.bind (run row17503Orientation.signs 8 0x312032a82194429392a142a1a2512130321032a8429682a58295a28592a14351a25164802130)) = box17503_11_gram1807_run32 := by decide +kernel

private def box17503_11_gram1807_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1807_run32.bind (run row17503Orientation.signs 8 0x312032a82194429392a142a1a2512130321032a84296))).map Grid.toRows)
private def box17503_11_gram1807_run40 : Option (Grid 11) := box17503_11_gram1807_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1807_run40_eq : (box17503_11_gram1807_run32.bind (run row17503Orientation.signs 8 0x312032a82194429392a142a1a2512130321032a84296)) = box17503_11_gram1807_run40 := by decide +kernel

private def box17503_11_gram1807_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1807_run40.bind (run row17503Orientation.signs 3 0x312032a82194))).map Grid.toRows)
private def box17503_11_gram1807_run48 : Option (Grid 11) := box17503_11_gram1807_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1807_run48_eq : (box17503_11_gram1807_run40.bind (run row17503Orientation.signs 3 0x312032a82194)) = box17503_11_gram1807_run48 := by decide +kernel

private theorem box17503_11_gram1807_run : box17503_11_gram1803_right.bind (run row17503Orientation.signs 51 0x312032a82194429392a142a1a2512130321032a8429682a58295a28592a14351a2516480213095a886a7a6978295329592a39381a251a9412150321097a895a891a451a460524251a941215053a891a851a850a891a4a94387a184a1a3814381a08184318031) = box17503_11_gram1807_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x312032a82194429392a142a1a2512130321032a8429682a58295a28592a14351a2516480213095a886a7a6978295329592a39381a251a9412150321097a895a891a451a460524251a941215053a891a851a850a891a4a94387a184a1a3814381a08184318031 box17503_11_gram1807_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x312032a82194429392a142a1a2512130321032a8429682a58295a28592a14351a2516480213095a886a7a6978295329592a39381a251a9412150321097a895a891a451a460524251a941215053a891a851a850a891a4 box17503_11_gram1807_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x312032a82194429392a142a1a2512130321032a8429682a58295a28592a14351a2516480213095a886a7a6978295329592a39381a251a9412150321097a895a891a451a46052 box17503_11_gram1807_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x312032a82194429392a142a1a2512130321032a8429682a58295a28592a14351a2516480213095a886a7a6978295329592a39381a251 box17503_11_gram1807_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x312032a82194429392a142a1a2512130321032a8429682a58295a28592a14351a25164802130 box17503_11_gram1807_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x312032a82194429392a142a1a2512130321032a84296 box17503_11_gram1807_run40_eq (box17503_11_gram1807_run48_eq))))))

def box17503_11_gram1807 : Tree 11 := .close 51 0x312032a82194429392a142a1a2512130321032a8429682a58295a28592a14351a2516480213095a886a7a6978295329592a39381a251a9412150321097a895a891a451a460524251a941215053a891a851a850a891a4a94387a184a1a3814381a08184318031
private theorem box17503_11_gram1807_checked : box17503_11_gram1807.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1803_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1807_run (by decide +kernel)

def box17503_11_gram1803 : Tree 11 := .split 4 0x954354a191a851a8 1 8 (163049309957412) box17503_11_gram1804 box17503_11_gram1807
private theorem box17503_11_gram1803_checked : box17503_11_gram1803.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1799_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1803_run box17503_11_gram1803_left_eq box17503_11_gram1803_right_eq box17503_11_gram1804_checked box17503_11_gram1807_checked

def box17503_11_gram1799 : Tree 11 := .split 12 0x504354a153a84381a37151a4718387a184a154a140a1a031 8 10 (-87089276379344) box17503_11_gram1800 box17503_11_gram1803
private theorem box17503_11_gram1799_checked : box17503_11_gram1799.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1798_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1799_run box17503_11_gram1799_left_eq box17503_11_gram1799_right_eq box17503_11_gram1800_checked box17503_11_gram1803_checked

private def box17503_11_gram1808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1798_right.bind (run row17503Orientation.signs 8 0xa94186a7a69791a451a454a1a94197a891a451a4a941519891a495a3a941a31053a891a8718387a184a154a150a140a1a081a031a310))).map Grid.toRows)
private def box17503_11_gram1808_run0 : Option (Grid 11) := box17503_11_gram1808_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1808_run0_eq : (box17503_11_gram1798_right.bind (run row17503Orientation.signs 8 0xa94186a7a69791a451a454a1a94197a891a451a4a941519891a495a3a941a31053a891a8718387a184a154a150a140a1a081a031a310)) = box17503_11_gram1808_run0 := by decide +kernel

private def box17503_11_gram1808_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1808_run0.bind (run row17503Orientation.signs 8 0xa94186a7a69791a451a454a1a94197a891a451a4a941519891a495a3a941a31053a891a87183))).map Grid.toRows)
private def box17503_11_gram1808_run8 : Option (Grid 11) := box17503_11_gram1808_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1808_run8_eq : (box17503_11_gram1808_run0.bind (run row17503Orientation.signs 8 0xa94186a7a69791a451a454a1a94197a891a451a4a941519891a495a3a941a31053a891a87183)) = box17503_11_gram1808_run8 := by decide +kernel

private def box17503_11_gram1808_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1808_run8.bind (run row17503Orientation.signs 8 0xa94186a7a69791a451a454a1a94197a891a451a4a941))).map Grid.toRows)
private def box17503_11_gram1808_run16 : Option (Grid 11) := box17503_11_gram1808_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1808_run16_eq : (box17503_11_gram1808_run8.bind (run row17503Orientation.signs 8 0xa94186a7a69791a451a454a1a94197a891a451a4a941)) = box17503_11_gram1808_run16 := by decide +kernel

private def box17503_11_gram1808_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1808_run16.bind (run row17503Orientation.signs 3 0xa94186a7a697))).map Grid.toRows)
private def box17503_11_gram1808_run24 : Option (Grid 11) := box17503_11_gram1808_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1808_run24_eq : (box17503_11_gram1808_run16.bind (run row17503Orientation.signs 3 0xa94186a7a697)) = box17503_11_gram1808_run24 := by decide +kernel

private theorem box17503_11_gram1808_run : box17503_11_gram1798_right.bind (run row17503Orientation.signs 27 0xa94186a7a69791a451a454a1a94197a891a451a4a941519891a495a3a941a31053a891a8718387a184a154a150a140a1a081a031a310) = box17503_11_gram1808_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa94186a7a69791a451a454a1a94197a891a451a4a941519891a495a3a941a31053a891a8718387a184a154a150a140a1a081a031a310 box17503_11_gram1808_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa94186a7a69791a451a454a1a94197a891a451a4a941519891a495a3a941a31053a891a87183 box17503_11_gram1808_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa94186a7a69791a451a454a1a94197a891a451a4a941 box17503_11_gram1808_run16_eq (box17503_11_gram1808_run24_eq)))

private def box17503_11_gram1808_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1808_run24 0 0 8 10 (-87089276379344) false).map Grid.toRows)
private def box17503_11_gram1808_left : Option (Grid 11) := box17503_11_gram1808_leftRows.map Grid.ofRows
private theorem box17503_11_gram1808_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1808_run24 0 0 8 10 (-87089276379344) false = box17503_11_gram1808_left := by decide +kernel

private def box17503_11_gram1808_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1808_run24 0 0 8 10 (-87089276379344) true).map Grid.toRows)
private def box17503_11_gram1808_right : Option (Grid 11) := box17503_11_gram1808_rightRows.map Grid.ofRows
private theorem box17503_11_gram1808_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1808_run24 0 0 8 10 (-87089276379344) true = box17503_11_gram1808_right := by decide +kernel

private def box17503_11_gram1809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1808_left.bind (run row17503Orientation.signs 8 0x905250429271903150312130321097a895a893a853a85198429654a19271725142513251a94164802150a31097a875a853a891a851a850a886a7a69791a4978387a184a1a981a381a081))).map Grid.toRows)
private def box17503_11_gram1809_run0 : Option (Grid 11) := box17503_11_gram1809_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1809_run0_eq : (box17503_11_gram1808_left.bind (run row17503Orientation.signs 8 0x905250429271903150312130321097a895a893a853a85198429654a19271725142513251a94164802150a31097a875a853a891a851a850a886a7a69791a4978387a184a1a981a381a081)) = box17503_11_gram1809_run0 := by decide +kernel

private def box17503_11_gram1809_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1809_run0.bind (run row17503Orientation.signs 8 0x905250429271903150312130321097a895a893a853a85198429654a19271725142513251a94164802150a31097a875a853a891a851a850a886a7))).map Grid.toRows)
private def box17503_11_gram1809_run8 : Option (Grid 11) := box17503_11_gram1809_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1809_run8_eq : (box17503_11_gram1809_run0.bind (run row17503Orientation.signs 8 0x905250429271903150312130321097a895a893a853a85198429654a19271725142513251a94164802150a31097a875a853a891a851a850a886a7)) = box17503_11_gram1809_run8 := by decide +kernel

private def box17503_11_gram1809_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1809_run8.bind (run row17503Orientation.signs 8 0x905250429271903150312130321097a895a893a853a85198429654a19271725142513251a94164802150))).map Grid.toRows)
private def box17503_11_gram1809_run16 : Option (Grid 11) := box17503_11_gram1809_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1809_run16_eq : (box17503_11_gram1809_run8.bind (run row17503Orientation.signs 8 0x905250429271903150312130321097a895a893a853a85198429654a19271725142513251a94164802150)) = box17503_11_gram1809_run16 := by decide +kernel

private def box17503_11_gram1809_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1809_run16.bind (run row17503Orientation.signs 8 0x905250429271903150312130321097a895a893a853a851984296))).map Grid.toRows)
private def box17503_11_gram1809_run24 : Option (Grid 11) := box17503_11_gram1809_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1809_run24_eq : (box17503_11_gram1809_run16.bind (run row17503Orientation.signs 8 0x905250429271903150312130321097a895a893a853a851984296)) = box17503_11_gram1809_run24 := by decide +kernel

private def box17503_11_gram1809_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1809_run24.bind (run row17503Orientation.signs 5 0x90525042927190315031))).map Grid.toRows)
private def box17503_11_gram1809_run32 : Option (Grid 11) := box17503_11_gram1809_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1809_run32_eq : (box17503_11_gram1809_run24.bind (run row17503Orientation.signs 5 0x90525042927190315031)) = box17503_11_gram1809_run32 := by decide +kernel

private theorem box17503_11_gram1809_run : box17503_11_gram1808_left.bind (run row17503Orientation.signs 37 0x905250429271903150312130321097a895a893a853a85198429654a19271725142513251a94164802150a31097a875a853a891a851a850a886a7a69791a4978387a184a1a981a381a081) = box17503_11_gram1809_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x905250429271903150312130321097a895a893a853a85198429654a19271725142513251a94164802150a31097a875a853a891a851a850a886a7a69791a4978387a184a1a981a381a081 box17503_11_gram1809_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x905250429271903150312130321097a895a893a853a85198429654a19271725142513251a94164802150a31097a875a853a891a851a850a886a7 box17503_11_gram1809_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x905250429271903150312130321097a895a893a853a85198429654a19271725142513251a94164802150 box17503_11_gram1809_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x905250429271903150312130321097a895a893a853a851984296 box17503_11_gram1809_run24_eq (box17503_11_gram1809_run32_eq))))

def box17503_11_gram1809 : Tree 11 := .close 37 0x905250429271903150312130321097a895a893a853a85198429654a19271725142513251a94164802150a31097a875a853a891a851a850a886a7a69791a4978387a184a1a981a381a081
private theorem box17503_11_gram1809_checked : box17503_11_gram1809.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1808_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1809_run (by decide +kernel)

private def box17503_11_gram1810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1808_right.bind (run row17503Orientation.signs 8 0xa142a251213032a84296829592a382a3a253a25164803240213042963295924360524381425164802150321095a893a8659886a7a697429651a46084605254a1849192717251a9416480215097a895a8659886a7a69791a451a46084605254a192a18491a251a941215097a895a875a853a891a851a850a8))).map Grid.toRows)
private def box17503_11_gram1810_run0 : Option (Grid 11) := box17503_11_gram1810_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1810_run0_eq : (box17503_11_gram1808_right.bind (run row17503Orientation.signs 8 0xa142a251213032a84296829592a382a3a253a25164803240213042963295924360524381425164802150321095a893a8659886a7a697429651a46084605254a1849192717251a9416480215097a895a8659886a7a69791a451a46084605254a192a18491a251a941215097a895a875a853a891a851a850a8)) = box17503_11_gram1810_run0 := by decide +kernel

private def box17503_11_gram1810_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1810_run0.bind (run row17503Orientation.signs 8 0xa142a251213032a84296829592a382a3a253a25164803240213042963295924360524381425164802150321095a893a8659886a7a697429651a46084605254a1849192717251a9416480215097a895a8659886a7a69791a451a46084605254a192a18491a251a941))).map Grid.toRows)
private def box17503_11_gram1810_run8 : Option (Grid 11) := box17503_11_gram1810_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1810_run8_eq : (box17503_11_gram1810_run0.bind (run row17503Orientation.signs 8 0xa142a251213032a84296829592a382a3a253a25164803240213042963295924360524381425164802150321095a893a8659886a7a697429651a46084605254a1849192717251a9416480215097a895a8659886a7a69791a451a46084605254a192a18491a251a941)) = box17503_11_gram1810_run8 := by decide +kernel

private def box17503_11_gram1810_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1810_run8.bind (run row17503Orientation.signs 8 0xa142a251213032a84296829592a382a3a253a25164803240213042963295924360524381425164802150321095a893a8659886a7a697429651a46084605254a1849192717251a9416480215097a895a8659886a7a69791a4))).map Grid.toRows)
private def box17503_11_gram1810_run16 : Option (Grid 11) := box17503_11_gram1810_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1810_run16_eq : (box17503_11_gram1810_run8.bind (run row17503Orientation.signs 8 0xa142a251213032a84296829592a382a3a253a25164803240213042963295924360524381425164802150321095a893a8659886a7a697429651a46084605254a1849192717251a9416480215097a895a8659886a7a69791a4)) = box17503_11_gram1810_run16 := by decide +kernel

private def box17503_11_gram1810_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1810_run16.bind (run row17503Orientation.signs 8 0xa142a251213032a84296829592a382a3a253a25164803240213042963295924360524381425164802150321095a893a8659886a7a697429651a46084605254a1849192717251a941))).map Grid.toRows)
private def box17503_11_gram1810_run24 : Option (Grid 11) := box17503_11_gram1810_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1810_run24_eq : (box17503_11_gram1810_run16.bind (run row17503Orientation.signs 8 0xa142a251213032a84296829592a382a3a253a25164803240213042963295924360524381425164802150321095a893a8659886a7a697429651a46084605254a1849192717251a941)) = box17503_11_gram1810_run24 := by decide +kernel

private def box17503_11_gram1810_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1810_run24.bind (run row17503Orientation.signs 8 0xa142a251213032a84296829592a382a3a253a25164803240213042963295924360524381425164802150321095a893a8659886a7a6974296))).map Grid.toRows)
private def box17503_11_gram1810_run32 : Option (Grid 11) := box17503_11_gram1810_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1810_run32_eq : (box17503_11_gram1810_run24.bind (run row17503Orientation.signs 8 0xa142a251213032a84296829592a382a3a253a25164803240213042963295924360524381425164802150321095a893a8659886a7a6974296)) = box17503_11_gram1810_run32 := by decide +kernel

private def box17503_11_gram1810_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1810_run32.bind (run row17503Orientation.signs 8 0xa142a251213032a84296829592a382a3a253a2516480324021304296329592436052438142516480))).map Grid.toRows)
private def box17503_11_gram1810_run40 : Option (Grid 11) := box17503_11_gram1810_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1810_run40_eq : (box17503_11_gram1810_run32.bind (run row17503Orientation.signs 8 0xa142a251213032a84296829592a382a3a253a2516480324021304296329592436052438142516480)) = box17503_11_gram1810_run40 := by decide +kernel

private def box17503_11_gram1810_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1810_run40.bind (run row17503Orientation.signs 8 0xa142a251213032a84296829592a382a3a253a25164803240))).map Grid.toRows)
private def box17503_11_gram1810_run48 : Option (Grid 11) := box17503_11_gram1810_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1810_run48_eq : (box17503_11_gram1810_run40.bind (run row17503Orientation.signs 8 0xa142a251213032a84296829592a382a3a253a25164803240)) = box17503_11_gram1810_run48 := by decide +kernel

private def box17503_11_gram1810_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1810_run48.bind (run row17503Orientation.signs 4 0xa142a251213032a8))).map Grid.toRows)
private def box17503_11_gram1810_run56 : Option (Grid 11) := box17503_11_gram1810_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1810_run56_eq : (box17503_11_gram1810_run48.bind (run row17503Orientation.signs 4 0xa142a251213032a8)) = box17503_11_gram1810_run56 := by decide +kernel

private theorem box17503_11_gram1810_run : box17503_11_gram1808_right.bind (run row17503Orientation.signs 60 0xa142a251213032a84296829592a382a3a253a25164803240213042963295924360524381425164802150321095a893a8659886a7a697429651a46084605254a1849192717251a9416480215097a895a8659886a7a69791a451a46084605254a192a18491a251a941215097a895a875a853a891a851a850a8) = box17503_11_gram1810_run56 :=
  run_from_eq row17503Orientation.signs 8 52 0xa142a251213032a84296829592a382a3a253a25164803240213042963295924360524381425164802150321095a893a8659886a7a697429651a46084605254a1849192717251a9416480215097a895a8659886a7a69791a451a46084605254a192a18491a251a941215097a895a875a853a891a851a850a8 box17503_11_gram1810_run0_eq (run_from_eq row17503Orientation.signs 8 44 0xa142a251213032a84296829592a382a3a253a25164803240213042963295924360524381425164802150321095a893a8659886a7a697429651a46084605254a1849192717251a9416480215097a895a8659886a7a69791a451a46084605254a192a18491a251a941 box17503_11_gram1810_run8_eq (run_from_eq row17503Orientation.signs 8 36 0xa142a251213032a84296829592a382a3a253a25164803240213042963295924360524381425164802150321095a893a8659886a7a697429651a46084605254a1849192717251a9416480215097a895a8659886a7a69791a4 box17503_11_gram1810_run16_eq (run_from_eq row17503Orientation.signs 8 28 0xa142a251213032a84296829592a382a3a253a25164803240213042963295924360524381425164802150321095a893a8659886a7a697429651a46084605254a1849192717251a941 box17503_11_gram1810_run24_eq (run_from_eq row17503Orientation.signs 8 20 0xa142a251213032a84296829592a382a3a253a25164803240213042963295924360524381425164802150321095a893a8659886a7a6974296 box17503_11_gram1810_run32_eq (run_from_eq row17503Orientation.signs 8 12 0xa142a251213032a84296829592a382a3a253a2516480324021304296329592436052438142516480 box17503_11_gram1810_run40_eq (run_from_eq row17503Orientation.signs 8 4 0xa142a251213032a84296829592a382a3a253a25164803240 box17503_11_gram1810_run48_eq (box17503_11_gram1810_run56_eq)))))))

def box17503_11_gram1810 : Tree 11 := .close 60 0xa142a251213032a84296829592a382a3a253a25164803240213042963295924360524381425164802150321095a893a8659886a7a697429651a46084605254a1849192717251a9416480215097a895a8659886a7a69791a451a46084605254a192a18491a251a941215097a895a875a853a891a851a850a8
private theorem box17503_11_gram1810_checked : box17503_11_gram1810.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1808_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1810_run (by decide +kernel)

def box17503_11_gram1808 : Tree 11 := .split 27 0xa94186a7a69791a451a454a1a94197a891a451a4a941519891a495a3a941a31053a891a8718387a184a154a150a140a1a081a031a310 8 10 (-87089276379344) box17503_11_gram1809 box17503_11_gram1810
private theorem box17503_11_gram1808_checked : box17503_11_gram1808.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1798_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1808_run box17503_11_gram1808_left_eq box17503_11_gram1808_right_eq box17503_11_gram1809_checked box17503_11_gram1810_checked

def box17503_11_gram1798 : Tree 11 := .split 5 0x903151989381a0818031 1 10 (161947168607978) box17503_11_gram1799 box17503_11_gram1808
private theorem box17503_11_gram1798_checked : box17503_11_gram1798.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1797_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1798_run box17503_11_gram1798_left_eq box17503_11_gram1798_right_eq box17503_11_gram1799_checked box17503_11_gram1808_checked

private def box17503_11_gram1811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1797_right.bind (run row17503Orientation.signs 8 0xa142a2512130321032a94296927172616451a25172514251a94165212130a3103210a1985198329591a451a4619454a392a375a1938165714351a251a941a031215064a997a895a875a853a861a850a8a198519891a451a487a195a154a1a941a031a31091a851a8a19891a450a1a981a0818031))).map Grid.toRows)
private def box17503_11_gram1811_run0 : Option (Grid 11) := box17503_11_gram1811_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1811_run0_eq : (box17503_11_gram1797_right.bind (run row17503Orientation.signs 8 0xa142a2512130321032a94296927172616451a25172514251a94165212130a3103210a1985198329591a451a4619454a392a375a1938165714351a251a941a031215064a997a895a875a853a861a850a8a198519891a451a487a195a154a1a941a031a31091a851a8a19891a450a1a981a0818031)) = box17503_11_gram1811_run0 := by decide +kernel

private def box17503_11_gram1811_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1811_run0.bind (run row17503Orientation.signs 8 0xa142a2512130321032a94296927172616451a25172514251a94165212130a3103210a1985198329591a451a4619454a392a375a1938165714351a251a941a031215064a997a895a875a853a861a850a8a198519891a451a487a195a154a1a941a031a310))).map Grid.toRows)
private def box17503_11_gram1811_run8 : Option (Grid 11) := box17503_11_gram1811_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1811_run8_eq : (box17503_11_gram1811_run0.bind (run row17503Orientation.signs 8 0xa142a2512130321032a94296927172616451a25172514251a94165212130a3103210a1985198329591a451a4619454a392a375a1938165714351a251a941a031215064a997a895a875a853a861a850a8a198519891a451a487a195a154a1a941a031a310)) = box17503_11_gram1811_run8 := by decide +kernel

private def box17503_11_gram1811_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1811_run8.bind (run row17503Orientation.signs 8 0xa142a2512130321032a94296927172616451a25172514251a94165212130a3103210a1985198329591a451a4619454a392a375a1938165714351a251a941a031215064a997a895a875a853a861a850a8a1985198))).map Grid.toRows)
private def box17503_11_gram1811_run16 : Option (Grid 11) := box17503_11_gram1811_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1811_run16_eq : (box17503_11_gram1811_run8.bind (run row17503Orientation.signs 8 0xa142a2512130321032a94296927172616451a25172514251a94165212130a3103210a1985198329591a451a4619454a392a375a1938165714351a251a941a031215064a997a895a875a853a861a850a8a1985198)) = box17503_11_gram1811_run16 := by decide +kernel

private def box17503_11_gram1811_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1811_run16.bind (run row17503Orientation.signs 8 0xa142a2512130321032a94296927172616451a25172514251a94165212130a3103210a1985198329591a451a4619454a392a375a1938165714351a251a941a031215064a9))).map Grid.toRows)
private def box17503_11_gram1811_run24 : Option (Grid 11) := box17503_11_gram1811_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1811_run24_eq : (box17503_11_gram1811_run16.bind (run row17503Orientation.signs 8 0xa142a2512130321032a94296927172616451a25172514251a94165212130a3103210a1985198329591a451a4619454a392a375a1938165714351a251a941a031215064a9)) = box17503_11_gram1811_run24 := by decide +kernel

private def box17503_11_gram1811_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1811_run24.bind (run row17503Orientation.signs 8 0xa142a2512130321032a94296927172616451a25172514251a94165212130a3103210a1985198329591a451a4619454a392a375a1))).map Grid.toRows)
private def box17503_11_gram1811_run32 : Option (Grid 11) := box17503_11_gram1811_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1811_run32_eq : (box17503_11_gram1811_run24.bind (run row17503Orientation.signs 8 0xa142a2512130321032a94296927172616451a25172514251a94165212130a3103210a1985198329591a451a4619454a392a375a1)) = box17503_11_gram1811_run32 := by decide +kernel

private def box17503_11_gram1811_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1811_run32.bind (run row17503Orientation.signs 8 0xa142a2512130321032a94296927172616451a25172514251a94165212130a3103210a198))).map Grid.toRows)
private def box17503_11_gram1811_run40 : Option (Grid 11) := box17503_11_gram1811_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1811_run40_eq : (box17503_11_gram1811_run32.bind (run row17503Orientation.signs 8 0xa142a2512130321032a94296927172616451a25172514251a94165212130a3103210a198)) = box17503_11_gram1811_run40 := by decide +kernel

private def box17503_11_gram1811_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1811_run40.bind (run row17503Orientation.signs 8 0xa142a2512130321032a94296927172616451a251))).map Grid.toRows)
private def box17503_11_gram1811_run48 : Option (Grid 11) := box17503_11_gram1811_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1811_run48_eq : (box17503_11_gram1811_run40.bind (run row17503Orientation.signs 8 0xa142a2512130321032a94296927172616451a251)) = box17503_11_gram1811_run48 := by decide +kernel

private def box17503_11_gram1811_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1811_run48.bind (run row17503Orientation.signs 2 0xa142a251))).map Grid.toRows)
private def box17503_11_gram1811_run56 : Option (Grid 11) := box17503_11_gram1811_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1811_run56_eq : (box17503_11_gram1811_run48.bind (run row17503Orientation.signs 2 0xa142a251)) = box17503_11_gram1811_run56 := by decide +kernel

private theorem box17503_11_gram1811_run : box17503_11_gram1797_right.bind (run row17503Orientation.signs 58 0xa142a2512130321032a94296927172616451a25172514251a94165212130a3103210a1985198329591a451a4619454a392a375a1938165714351a251a941a031215064a997a895a875a853a861a850a8a198519891a451a487a195a154a1a941a031a31091a851a8a19891a450a1a981a0818031) = box17503_11_gram1811_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0xa142a2512130321032a94296927172616451a25172514251a94165212130a3103210a1985198329591a451a4619454a392a375a1938165714351a251a941a031215064a997a895a875a853a861a850a8a198519891a451a487a195a154a1a941a031a31091a851a8a19891a450a1a981a0818031 box17503_11_gram1811_run0_eq (run_from_eq row17503Orientation.signs 8 42 0xa142a2512130321032a94296927172616451a25172514251a94165212130a3103210a1985198329591a451a4619454a392a375a1938165714351a251a941a031215064a997a895a875a853a861a850a8a198519891a451a487a195a154a1a941a031a310 box17503_11_gram1811_run8_eq (run_from_eq row17503Orientation.signs 8 34 0xa142a2512130321032a94296927172616451a25172514251a94165212130a3103210a1985198329591a451a4619454a392a375a1938165714351a251a941a031215064a997a895a875a853a861a850a8a1985198 box17503_11_gram1811_run16_eq (run_from_eq row17503Orientation.signs 8 26 0xa142a2512130321032a94296927172616451a25172514251a94165212130a3103210a1985198329591a451a4619454a392a375a1938165714351a251a941a031215064a9 box17503_11_gram1811_run24_eq (run_from_eq row17503Orientation.signs 8 18 0xa142a2512130321032a94296927172616451a25172514251a94165212130a3103210a1985198329591a451a4619454a392a375a1 box17503_11_gram1811_run32_eq (run_from_eq row17503Orientation.signs 8 10 0xa142a2512130321032a94296927172616451a25172514251a94165212130a3103210a198 box17503_11_gram1811_run40_eq (run_from_eq row17503Orientation.signs 8 2 0xa142a2512130321032a94296927172616451a251 box17503_11_gram1811_run48_eq (box17503_11_gram1811_run56_eq)))))))

def box17503_11_gram1811 : Tree 11 := .close 58 0xa142a2512130321032a94296927172616451a25172514251a94165212130a3103210a1985198329591a451a4619454a392a375a1938165714351a251a941a031215064a997a895a875a853a861a850a8a198519891a451a487a195a154a1a941a031a31091a851a8a19891a450a1a981a0818031
private theorem box17503_11_gram1811_checked : box17503_11_gram1811.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1797_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1811_run (by decide +kernel)

def box17503_11_gram1797 : Tree 11 := .split 4 0x91a451a4a94191a8 1 8 (175158244879040) box17503_11_gram1798 box17503_11_gram1811
theorem box17503_11_gram1797_checked : box17503_11_gram1797.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1796_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1797_run box17503_11_gram1797_left_eq box17503_11_gram1797_right_eq box17503_11_gram1798_checked box17503_11_gram1811_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
