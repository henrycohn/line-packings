module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_10_gram1308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1294_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_10_gram1308_run0 : Option (Grid 11) := box17503_10_gram1308_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1308_run0_eq : (box17503_10_gram1294_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_10_gram1308_run0 := by decide +kernel

private theorem box17503_10_gram1308_run : box17503_10_gram1294_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_10_gram1308_run0 :=
  box17503_10_gram1308_run0_eq

private def box17503_10_gram1308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1308_run0 0 0 8 10 (-86218335450391) false).map Grid.toRows)
private def box17503_10_gram1308_left : Option (Grid 11) := box17503_10_gram1308_leftRows.map Grid.ofRows
private theorem box17503_10_gram1308_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1308_run0 0 0 8 10 (-86218335450391) false = box17503_10_gram1308_left := by decide +kernel

private def box17503_10_gram1308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1308_run0 0 0 8 10 (-86218335450391) true).map Grid.toRows)
private def box17503_10_gram1308_right : Option (Grid 11) := box17503_10_gram1308_rightRows.map Grid.ofRows
private theorem box17503_10_gram1308_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1308_run0 0 0 8 10 (-86218335450391) true = box17503_10_gram1308_right := by decide +kernel

private def box17503_10_gram1309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1308_left.bind (run row17503Orientation.signs 8 0x903154a1938153a891a851a8a981a381))).map Grid.toRows)
private def box17503_10_gram1309_run0 : Option (Grid 11) := box17503_10_gram1309_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1309_run0_eq : (box17503_10_gram1308_left.bind (run row17503Orientation.signs 8 0x903154a1938153a891a851a8a981a381)) = box17503_10_gram1309_run0 := by decide +kernel

private theorem box17503_10_gram1309_run : box17503_10_gram1308_left.bind (run row17503Orientation.signs 8 0x903154a1938153a891a851a8a981a381) = box17503_10_gram1309_run0 :=
  box17503_10_gram1309_run0_eq

private def box17503_10_gram1309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1309_run0 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram1309_left : Option (Grid 11) := box17503_10_gram1309_leftRows.map Grid.ofRows
private theorem box17503_10_gram1309_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1309_run0 0 0 1 8 (162490318342379) false = box17503_10_gram1309_left := by decide +kernel

private def box17503_10_gram1309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1309_run0 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram1309_right : Option (Grid 11) := box17503_10_gram1309_rightRows.map Grid.ofRows
private theorem box17503_10_gram1309_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1309_run0 0 0 1 8 (162490318342379) true = box17503_10_gram1309_right := by decide +kernel

private def box17503_10_gram1310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1309_left.bind (run row17503Orientation.signs 8 0xa251215050a84381a081a03151a8954384a1a381938143818031))).map Grid.toRows)
private def box17503_10_gram1310_run0 : Option (Grid 11) := box17503_10_gram1310_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1310_run0_eq : (box17503_10_gram1309_left.bind (run row17503Orientation.signs 8 0xa251215050a84381a081a03151a8954384a1a381938143818031)) = box17503_10_gram1310_run0 := by decide +kernel

private def box17503_10_gram1310_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1310_run0.bind (run row17503Orientation.signs 5 0xa251215050a84381a081))).map Grid.toRows)
private def box17503_10_gram1310_run8 : Option (Grid 11) := box17503_10_gram1310_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1310_run8_eq : (box17503_10_gram1310_run0.bind (run row17503Orientation.signs 5 0xa251215050a84381a081)) = box17503_10_gram1310_run8 := by decide +kernel

private theorem box17503_10_gram1310_run : box17503_10_gram1309_left.bind (run row17503Orientation.signs 13 0xa251215050a84381a081a03151a8954384a1a381938143818031) = box17503_10_gram1310_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa251215050a84381a081a03151a8954384a1a381938143818031 box17503_10_gram1310_run0_eq (box17503_10_gram1310_run8_eq)

private def box17503_10_gram1310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1310_run8 0 0 1 10 (142582292553344) false).map Grid.toRows)
private def box17503_10_gram1310_left : Option (Grid 11) := box17503_10_gram1310_leftRows.map Grid.ofRows
private theorem box17503_10_gram1310_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1310_run8 0 0 1 10 (142582292553344) false = box17503_10_gram1310_left := by decide +kernel

private def box17503_10_gram1310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1310_run8 0 0 1 10 (142582292553344) true).map Grid.toRows)
private def box17503_10_gram1310_right : Option (Grid 11) := box17503_10_gram1310_rightRows.map Grid.ofRows
private theorem box17503_10_gram1310_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1310_run8 0 0 1 10 (142582292553344) true = box17503_10_gram1310_right := by decide +kernel

private def box17503_10_gram1311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1310_left.bind (run row17503Orientation.signs 8 0x84208410421082a921a9409890a2905292a142a1a94191802130321032a88295a285905292a1908182a021a095a8a285a9434381425182a084a140a1a381a081))).map Grid.toRows)
private def box17503_10_gram1311_run0 : Option (Grid 11) := box17503_10_gram1311_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1311_run0_eq : (box17503_10_gram1310_left.bind (run row17503Orientation.signs 8 0x84208410421082a921a9409890a2905292a142a1a94191802130321032a88295a285905292a1908182a021a095a8a285a9434381425182a084a140a1a381a081)) = box17503_10_gram1311_run0 := by decide +kernel

private def box17503_10_gram1311_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1311_run0.bind (run row17503Orientation.signs 8 0x84208410421082a921a9409890a2905292a142a1a94191802130321032a88295a285905292a1908182a021a095a8a285))).map Grid.toRows)
private def box17503_10_gram1311_run8 : Option (Grid 11) := box17503_10_gram1311_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1311_run8_eq : (box17503_10_gram1311_run0.bind (run row17503Orientation.signs 8 0x84208410421082a921a9409890a2905292a142a1a94191802130321032a88295a285905292a1908182a021a095a8a285)) = box17503_10_gram1311_run8 := by decide +kernel

private def box17503_10_gram1311_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1311_run8.bind (run row17503Orientation.signs 8 0x84208410421082a921a9409890a2905292a142a1a94191802130321032a88295))).map Grid.toRows)
private def box17503_10_gram1311_run16 : Option (Grid 11) := box17503_10_gram1311_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1311_run16_eq : (box17503_10_gram1311_run8.bind (run row17503Orientation.signs 8 0x84208410421082a921a9409890a2905292a142a1a94191802130321032a88295)) = box17503_10_gram1311_run16 := by decide +kernel

private def box17503_10_gram1311_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1311_run16.bind (run row17503Orientation.signs 8 0x84208410421082a921a9409890a29052))).map Grid.toRows)
private def box17503_10_gram1311_run24 : Option (Grid 11) := box17503_10_gram1311_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1311_run24_eq : (box17503_10_gram1311_run16.bind (run row17503Orientation.signs 8 0x84208410421082a921a9409890a29052)) = box17503_10_gram1311_run24 := by decide +kernel

private theorem box17503_10_gram1311_run : box17503_10_gram1310_left.bind (run row17503Orientation.signs 32 0x84208410421082a921a9409890a2905292a142a1a94191802130321032a88295a285905292a1908182a021a095a8a285a9434381425182a084a140a1a381a081) = box17503_10_gram1311_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x84208410421082a921a9409890a2905292a142a1a94191802130321032a88295a285905292a1908182a021a095a8a285a9434381425182a084a140a1a381a081 box17503_10_gram1311_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x84208410421082a921a9409890a2905292a142a1a94191802130321032a88295a285905292a1908182a021a095a8a285 box17503_10_gram1311_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x84208410421082a921a9409890a2905292a142a1a94191802130321032a88295 box17503_10_gram1311_run16_eq (box17503_10_gram1311_run24_eq)))

def box17503_10_gram1311 : Tree 11 := .close 32 0x84208410421082a921a9409890a2905292a142a1a94191802130321032a88295a285905292a1908182a021a095a8a285a9434381425182a084a140a1a381a081
private theorem box17503_10_gram1311_checked : box17503_10_gram1311.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1310_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1311_run (by decide +kernel)

private def box17503_10_gram1312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1310_right.bind (run row17503Orientation.signs 8 0x90737092976270629052605292a1938190816571a2717261a2517251918021306120321032a88295a28561949052605275a192a16571a25121306120321064a995a832a85198829591a46194a9439381918064a995a8a9439052605275a192a1938143819081a25182a0215095a891a851a850a891a47183a94387a184a1a381a081))).map Grid.toRows)
private def box17503_10_gram1312_run0 : Option (Grid 11) := box17503_10_gram1312_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1312_run0_eq : (box17503_10_gram1310_right.bind (run row17503Orientation.signs 8 0x90737092976270629052605292a1938190816571a2717261a2517251918021306120321032a88295a28561949052605275a192a16571a25121306120321064a995a832a85198829591a46194a9439381918064a995a8a9439052605275a192a1938143819081a25182a0215095a891a851a850a891a47183a94387a184a1a381a081)) = box17503_10_gram1312_run0 := by decide +kernel

private def box17503_10_gram1312_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1312_run0.bind (run row17503Orientation.signs 8 0x90737092976270629052605292a1938190816571a2717261a2517251918021306120321032a88295a28561949052605275a192a16571a25121306120321064a995a832a85198829591a46194a9439381918064a995a8a9439052605275a192a1938143819081a25182a0215095a891a851a8))).map Grid.toRows)
private def box17503_10_gram1312_run8 : Option (Grid 11) := box17503_10_gram1312_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1312_run8_eq : (box17503_10_gram1312_run0.bind (run row17503Orientation.signs 8 0x90737092976270629052605292a1938190816571a2717261a2517251918021306120321032a88295a28561949052605275a192a16571a25121306120321064a995a832a85198829591a46194a9439381918064a995a8a9439052605275a192a1938143819081a25182a0215095a891a851a8)) = box17503_10_gram1312_run8 := by decide +kernel

private def box17503_10_gram1312_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1312_run8.bind (run row17503Orientation.signs 8 0x90737092976270629052605292a1938190816571a2717261a2517251918021306120321032a88295a28561949052605275a192a16571a25121306120321064a995a832a85198829591a46194a9439381918064a995a8a9439052605275a192a19381))).map Grid.toRows)
private def box17503_10_gram1312_run16 : Option (Grid 11) := box17503_10_gram1312_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1312_run16_eq : (box17503_10_gram1312_run8.bind (run row17503Orientation.signs 8 0x90737092976270629052605292a1938190816571a2717261a2517251918021306120321032a88295a28561949052605275a192a16571a25121306120321064a995a832a85198829591a46194a9439381918064a995a8a9439052605275a192a19381)) = box17503_10_gram1312_run16 := by decide +kernel

private def box17503_10_gram1312_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1312_run16.bind (run row17503Orientation.signs 8 0x90737092976270629052605292a1938190816571a2717261a2517251918021306120321032a88295a28561949052605275a192a16571a25121306120321064a995a832a85198829591a46194a94393819180))).map Grid.toRows)
private def box17503_10_gram1312_run24 : Option (Grid 11) := box17503_10_gram1312_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1312_run24_eq : (box17503_10_gram1312_run16.bind (run row17503Orientation.signs 8 0x90737092976270629052605292a1938190816571a2717261a2517251918021306120321032a88295a28561949052605275a192a16571a25121306120321064a995a832a85198829591a46194a94393819180)) = box17503_10_gram1312_run24 := by decide +kernel

private def box17503_10_gram1312_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1312_run24.bind (run row17503Orientation.signs 8 0x90737092976270629052605292a1938190816571a2717261a2517251918021306120321032a88295a28561949052605275a192a16571a25121306120321064a995a8))).map Grid.toRows)
private def box17503_10_gram1312_run32 : Option (Grid 11) := box17503_10_gram1312_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1312_run32_eq : (box17503_10_gram1312_run24.bind (run row17503Orientation.signs 8 0x90737092976270629052605292a1938190816571a2717261a2517251918021306120321032a88295a28561949052605275a192a16571a25121306120321064a995a8)) = box17503_10_gram1312_run32 := by decide +kernel

private def box17503_10_gram1312_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1312_run32.bind (run row17503Orientation.signs 8 0x90737092976270629052605292a1938190816571a2717261a2517251918021306120321032a88295a28561949052605275a1))).map Grid.toRows)
private def box17503_10_gram1312_run40 : Option (Grid 11) := box17503_10_gram1312_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1312_run40_eq : (box17503_10_gram1312_run32.bind (run row17503Orientation.signs 8 0x90737092976270629052605292a1938190816571a2717261a2517251918021306120321032a88295a28561949052605275a1)) = box17503_10_gram1312_run40 := by decide +kernel

private def box17503_10_gram1312_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1312_run40.bind (run row17503Orientation.signs 8 0x90737092976270629052605292a1938190816571a2717261a2517251918021306120))).map Grid.toRows)
private def box17503_10_gram1312_run48 : Option (Grid 11) := box17503_10_gram1312_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1312_run48_eq : (box17503_10_gram1312_run40.bind (run row17503Orientation.signs 8 0x90737092976270629052605292a1938190816571a2717261a2517251918021306120)) = box17503_10_gram1312_run48 := by decide +kernel

private def box17503_10_gram1312_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1312_run48.bind (run row17503Orientation.signs 8 0x90737092976270629052605292a193819081))).map Grid.toRows)
private def box17503_10_gram1312_run56 : Option (Grid 11) := box17503_10_gram1312_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1312_run56_eq : (box17503_10_gram1312_run48.bind (run row17503Orientation.signs 8 0x90737092976270629052605292a193819081)) = box17503_10_gram1312_run56 := by decide +kernel

private def box17503_10_gram1312_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1312_run56.bind (run row17503Orientation.signs 1 0x9073))).map Grid.toRows)
private def box17503_10_gram1312_run64 : Option (Grid 11) := box17503_10_gram1312_run64Rows.map Grid.ofRows
private theorem box17503_10_gram1312_run64_eq : (box17503_10_gram1312_run56.bind (run row17503Orientation.signs 1 0x9073)) = box17503_10_gram1312_run64 := by decide +kernel

private theorem box17503_10_gram1312_run : box17503_10_gram1310_right.bind (run row17503Orientation.signs 65 0x90737092976270629052605292a1938190816571a2717261a2517251918021306120321032a88295a28561949052605275a192a16571a25121306120321064a995a832a85198829591a46194a9439381918064a995a8a9439052605275a192a1938143819081a25182a0215095a891a851a850a891a47183a94387a184a1a381a081) = box17503_10_gram1312_run64 :=
  run_from_eq row17503Orientation.signs 8 57 0x90737092976270629052605292a1938190816571a2717261a2517251918021306120321032a88295a28561949052605275a192a16571a25121306120321064a995a832a85198829591a46194a9439381918064a995a8a9439052605275a192a1938143819081a25182a0215095a891a851a850a891a47183a94387a184a1a381a081 box17503_10_gram1312_run0_eq (run_from_eq row17503Orientation.signs 8 49 0x90737092976270629052605292a1938190816571a2717261a2517251918021306120321032a88295a28561949052605275a192a16571a25121306120321064a995a832a85198829591a46194a9439381918064a995a8a9439052605275a192a1938143819081a25182a0215095a891a851a8 box17503_10_gram1312_run8_eq (run_from_eq row17503Orientation.signs 8 41 0x90737092976270629052605292a1938190816571a2717261a2517251918021306120321032a88295a28561949052605275a192a16571a25121306120321064a995a832a85198829591a46194a9439381918064a995a8a9439052605275a192a19381 box17503_10_gram1312_run16_eq (run_from_eq row17503Orientation.signs 8 33 0x90737092976270629052605292a1938190816571a2717261a2517251918021306120321032a88295a28561949052605275a192a16571a25121306120321064a995a832a85198829591a46194a94393819180 box17503_10_gram1312_run24_eq (run_from_eq row17503Orientation.signs 8 25 0x90737092976270629052605292a1938190816571a2717261a2517251918021306120321032a88295a28561949052605275a192a16571a25121306120321064a995a8 box17503_10_gram1312_run32_eq (run_from_eq row17503Orientation.signs 8 17 0x90737092976270629052605292a1938190816571a2717261a2517251918021306120321032a88295a28561949052605275a1 box17503_10_gram1312_run40_eq (run_from_eq row17503Orientation.signs 8 9 0x90737092976270629052605292a1938190816571a2717261a2517251918021306120 box17503_10_gram1312_run48_eq (run_from_eq row17503Orientation.signs 8 1 0x90737092976270629052605292a193819081 box17503_10_gram1312_run56_eq (box17503_10_gram1312_run64_eq))))))))

def box17503_10_gram1312 : Tree 11 := .close 65 0x90737092976270629052605292a1938190816571a2717261a2517251918021306120321032a88295a28561949052605275a192a16571a25121306120321064a995a832a85198829591a46194a9439381918064a995a8a9439052605275a192a1938143819081a25182a0215095a891a851a850a891a47183a94387a184a1a381a081
private theorem box17503_10_gram1312_checked : box17503_10_gram1312.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1310_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1312_run (by decide +kernel)

def box17503_10_gram1310 : Tree 11 := .split 13 0xa251215050a84381a081a03151a8954384a1a381938143818031 1 10 (142582292553344) box17503_10_gram1311 box17503_10_gram1312
private theorem box17503_10_gram1310_checked : box17503_10_gram1310.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1309_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1310_run box17503_10_gram1310_left_eq box17503_10_gram1310_right_eq box17503_10_gram1311_checked box17503_10_gram1312_checked

private def box17503_10_gram1313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1309_right.bind (run row17503Orientation.signs 8 0x5198938195a891a89543a9819381438184318031))).map Grid.toRows)
private def box17503_10_gram1313_run0 : Option (Grid 11) := box17503_10_gram1313_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1313_run0_eq : (box17503_10_gram1309_right.bind (run row17503Orientation.signs 8 0x5198938195a891a89543a9819381438184318031)) = box17503_10_gram1313_run0 := by decide +kernel

private def box17503_10_gram1313_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1313_run0.bind (run row17503Orientation.signs 2 0x51989381))).map Grid.toRows)
private def box17503_10_gram1313_run8 : Option (Grid 11) := box17503_10_gram1313_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1313_run8_eq : (box17503_10_gram1313_run0.bind (run row17503Orientation.signs 2 0x51989381)) = box17503_10_gram1313_run8 := by decide +kernel

private theorem box17503_10_gram1313_run : box17503_10_gram1309_right.bind (run row17503Orientation.signs 10 0x5198938195a891a89543a9819381438184318031) = box17503_10_gram1313_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x5198938195a891a89543a9819381438184318031 box17503_10_gram1313_run0_eq (box17503_10_gram1313_run8_eq)

private def box17503_10_gram1313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1313_run8 0 0 1 10 (142582292553344) false).map Grid.toRows)
private def box17503_10_gram1313_left : Option (Grid 11) := box17503_10_gram1313_leftRows.map Grid.ofRows
private theorem box17503_10_gram1313_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1313_run8 0 0 1 10 (142582292553344) false = box17503_10_gram1313_left := by decide +kernel

private def box17503_10_gram1313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1313_run8 0 0 1 10 (142582292553344) true).map Grid.toRows)
private def box17503_10_gram1313_right : Option (Grid 11) := box17503_10_gram1313_rightRows.map Grid.ofRows
private theorem box17503_10_gram1313_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1313_run8 0 0 1 10 (142582292553344) true = box17503_10_gram1313_right := by decide +kernel

private def box17503_10_gram1314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1313_left.bind (run row17503Orientation.signs 8 0x829592a1a2858295619475a14381a25164a995a851a8718387a184a192a1a251a941))).map Grid.toRows)
private def box17503_10_gram1314_run0 : Option (Grid 11) := box17503_10_gram1314_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1314_run0_eq : (box17503_10_gram1313_left.bind (run row17503Orientation.signs 8 0x829592a1a2858295619475a14381a25164a995a851a8718387a184a192a1a251a941)) = box17503_10_gram1314_run0 := by decide +kernel

private def box17503_10_gram1314_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1314_run0.bind (run row17503Orientation.signs 8 0x829592a1a2858295619475a14381a25164a9))).map Grid.toRows)
private def box17503_10_gram1314_run8 : Option (Grid 11) := box17503_10_gram1314_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1314_run8_eq : (box17503_10_gram1314_run0.bind (run row17503Orientation.signs 8 0x829592a1a2858295619475a14381a25164a9)) = box17503_10_gram1314_run8 := by decide +kernel

private def box17503_10_gram1314_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1314_run8.bind (run row17503Orientation.signs 1 0x8295))).map Grid.toRows)
private def box17503_10_gram1314_run16 : Option (Grid 11) := box17503_10_gram1314_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1314_run16_eq : (box17503_10_gram1314_run8.bind (run row17503Orientation.signs 1 0x8295)) = box17503_10_gram1314_run16 := by decide +kernel

private theorem box17503_10_gram1314_run : box17503_10_gram1313_left.bind (run row17503Orientation.signs 17 0x829592a1a2858295619475a14381a25164a995a851a8718387a184a192a1a251a941) = box17503_10_gram1314_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x829592a1a2858295619475a14381a25164a995a851a8718387a184a192a1a251a941 box17503_10_gram1314_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x829592a1a2858295619475a14381a25164a9 box17503_10_gram1314_run8_eq (box17503_10_gram1314_run16_eq))

private def box17503_10_gram1314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1314_run16 0 0 8 10 (-92480997350719) false).map Grid.toRows)
private def box17503_10_gram1314_left : Option (Grid 11) := box17503_10_gram1314_leftRows.map Grid.ofRows
private theorem box17503_10_gram1314_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1314_run16 0 0 8 10 (-92480997350719) false = box17503_10_gram1314_left := by decide +kernel

private def box17503_10_gram1314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1314_run16 0 0 8 10 (-92480997350719) true).map Grid.toRows)
private def box17503_10_gram1314_right : Option (Grid 11) := box17503_10_gram1314_rightRows.map Grid.ofRows
private theorem box17503_10_gram1314_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1314_run16 0 0 8 10 (-92480997350719) true = box17503_10_gram1314_right := by decide +kernel

private def box17503_10_gram1315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1314_left.bind (run row17503Orientation.signs 8 0x907370929072976292a1a2717261a25172512130612032103295619492a3605297a175a170a1938190816571a251a9415031215064a995a853a891a861a851a850a87183a943504387a140a1a381a081))).map Grid.toRows)
private def box17503_10_gram1315_run0 : Option (Grid 11) := box17503_10_gram1315_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1315_run0_eq : (box17503_10_gram1314_left.bind (run row17503Orientation.signs 8 0x907370929072976292a1a2717261a25172512130612032103295619492a3605297a175a170a1938190816571a251a9415031215064a995a853a891a861a851a850a87183a943504387a140a1a381a081)) = box17503_10_gram1315_run0 := by decide +kernel

private def box17503_10_gram1315_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1315_run0.bind (run row17503Orientation.signs 8 0x907370929072976292a1a2717261a25172512130612032103295619492a3605297a175a170a1938190816571a251a9415031215064a995a853a891a861a851a8))).map Grid.toRows)
private def box17503_10_gram1315_run8 : Option (Grid 11) := box17503_10_gram1315_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1315_run8_eq : (box17503_10_gram1315_run0.bind (run row17503Orientation.signs 8 0x907370929072976292a1a2717261a25172512130612032103295619492a3605297a175a170a1938190816571a251a9415031215064a995a853a891a861a851a8)) = box17503_10_gram1315_run8 := by decide +kernel

private def box17503_10_gram1315_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1315_run8.bind (run row17503Orientation.signs 8 0x907370929072976292a1a2717261a25172512130612032103295619492a3605297a175a170a1938190816571a251a941))).map Grid.toRows)
private def box17503_10_gram1315_run16 : Option (Grid 11) := box17503_10_gram1315_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1315_run16_eq : (box17503_10_gram1315_run8.bind (run row17503Orientation.signs 8 0x907370929072976292a1a2717261a25172512130612032103295619492a3605297a175a170a1938190816571a251a941)) = box17503_10_gram1315_run16 := by decide +kernel

private def box17503_10_gram1315_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1315_run16.bind (run row17503Orientation.signs 8 0x907370929072976292a1a2717261a25172512130612032103295619492a36052))).map Grid.toRows)
private def box17503_10_gram1315_run24 : Option (Grid 11) := box17503_10_gram1315_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1315_run24_eq : (box17503_10_gram1315_run16.bind (run row17503Orientation.signs 8 0x907370929072976292a1a2717261a25172512130612032103295619492a36052)) = box17503_10_gram1315_run24 := by decide +kernel

private def box17503_10_gram1315_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1315_run24.bind (run row17503Orientation.signs 8 0x907370929072976292a1a2717261a251))).map Grid.toRows)
private def box17503_10_gram1315_run32 : Option (Grid 11) := box17503_10_gram1315_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1315_run32_eq : (box17503_10_gram1315_run24.bind (run row17503Orientation.signs 8 0x907370929072976292a1a2717261a251)) = box17503_10_gram1315_run32 := by decide +kernel

private theorem box17503_10_gram1315_run : box17503_10_gram1314_left.bind (run row17503Orientation.signs 40 0x907370929072976292a1a2717261a25172512130612032103295619492a3605297a175a170a1938190816571a251a9415031215064a995a853a891a861a851a850a87183a943504387a140a1a381a081) = box17503_10_gram1315_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x907370929072976292a1a2717261a25172512130612032103295619492a3605297a175a170a1938190816571a251a9415031215064a995a853a891a861a851a850a87183a943504387a140a1a381a081 box17503_10_gram1315_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x907370929072976292a1a2717261a25172512130612032103295619492a3605297a175a170a1938190816571a251a9415031215064a995a853a891a861a851a8 box17503_10_gram1315_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x907370929072976292a1a2717261a25172512130612032103295619492a3605297a175a170a1938190816571a251a941 box17503_10_gram1315_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x907370929072976292a1a2717261a25172512130612032103295619492a36052 box17503_10_gram1315_run24_eq (box17503_10_gram1315_run32_eq))))

def box17503_10_gram1315 : Tree 11 := .close 40 0x907370929072976292a1a2717261a25172512130612032103295619492a3605297a175a170a1938190816571a251a9415031215064a995a853a891a861a851a850a87183a943504387a140a1a381a081
private theorem box17503_10_gram1315_checked : box17503_10_gram1315.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1314_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1315_run (by decide +kernel)

private def box17503_10_gram1316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1314_right.bind (run row17503Orientation.signs 8 0x8064409364538692609263729052605292a19081a2717261a251725182316521502121306120321032a8659882a582956194605275a154a192a1a25121a095a853a891a851a850a8a28584a140a1a381a081))).map Grid.toRows)
private def box17503_10_gram1316_run0 : Option (Grid 11) := box17503_10_gram1316_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1316_run0_eq : (box17503_10_gram1314_right.bind (run row17503Orientation.signs 8 0x8064409364538692609263729052605292a19081a2717261a251725182316521502121306120321032a8659882a582956194605275a154a192a1a25121a095a853a891a851a850a8a28584a140a1a381a081)) = box17503_10_gram1316_run0 := by decide +kernel

private def box17503_10_gram1316_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1316_run0.bind (run row17503Orientation.signs 8 0x8064409364538692609263729052605292a19081a2717261a251725182316521502121306120321032a8659882a582956194605275a154a192a1a25121a095a853a8))).map Grid.toRows)
private def box17503_10_gram1316_run8 : Option (Grid 11) := box17503_10_gram1316_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1316_run8_eq : (box17503_10_gram1316_run0.bind (run row17503Orientation.signs 8 0x8064409364538692609263729052605292a19081a2717261a251725182316521502121306120321032a8659882a582956194605275a154a192a1a25121a095a853a8)) = box17503_10_gram1316_run8 := by decide +kernel

private def box17503_10_gram1316_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1316_run8.bind (run row17503Orientation.signs 8 0x8064409364538692609263729052605292a19081a2717261a251725182316521502121306120321032a8659882a582956194))).map Grid.toRows)
private def box17503_10_gram1316_run16 : Option (Grid 11) := box17503_10_gram1316_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1316_run16_eq : (box17503_10_gram1316_run8.bind (run row17503Orientation.signs 8 0x8064409364538692609263729052605292a19081a2717261a251725182316521502121306120321032a8659882a582956194)) = box17503_10_gram1316_run16 := by decide +kernel

private def box17503_10_gram1316_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1316_run16.bind (run row17503Orientation.signs 8 0x8064409364538692609263729052605292a19081a2717261a2517251823165215021))).map Grid.toRows)
private def box17503_10_gram1316_run24 : Option (Grid 11) := box17503_10_gram1316_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1316_run24_eq : (box17503_10_gram1316_run16.bind (run row17503Orientation.signs 8 0x8064409364538692609263729052605292a19081a2717261a2517251823165215021)) = box17503_10_gram1316_run24 := by decide +kernel

private def box17503_10_gram1316_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1316_run24.bind (run row17503Orientation.signs 8 0x8064409364538692609263729052605292a1))).map Grid.toRows)
private def box17503_10_gram1316_run32 : Option (Grid 11) := box17503_10_gram1316_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1316_run32_eq : (box17503_10_gram1316_run24.bind (run row17503Orientation.signs 8 0x8064409364538692609263729052605292a1)) = box17503_10_gram1316_run32 := by decide +kernel

private def box17503_10_gram1316_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1316_run32.bind (run row17503Orientation.signs 1 0x8064))).map Grid.toRows)
private def box17503_10_gram1316_run40 : Option (Grid 11) := box17503_10_gram1316_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1316_run40_eq : (box17503_10_gram1316_run32.bind (run row17503Orientation.signs 1 0x8064)) = box17503_10_gram1316_run40 := by decide +kernel

private theorem box17503_10_gram1316_run : box17503_10_gram1314_right.bind (run row17503Orientation.signs 41 0x8064409364538692609263729052605292a19081a2717261a251725182316521502121306120321032a8659882a582956194605275a154a192a1a25121a095a853a891a851a850a8a28584a140a1a381a081) = box17503_10_gram1316_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x8064409364538692609263729052605292a19081a2717261a251725182316521502121306120321032a8659882a582956194605275a154a192a1a25121a095a853a891a851a850a8a28584a140a1a381a081 box17503_10_gram1316_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x8064409364538692609263729052605292a19081a2717261a251725182316521502121306120321032a8659882a582956194605275a154a192a1a25121a095a853a8 box17503_10_gram1316_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x8064409364538692609263729052605292a19081a2717261a251725182316521502121306120321032a8659882a582956194 box17503_10_gram1316_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x8064409364538692609263729052605292a19081a2717261a2517251823165215021 box17503_10_gram1316_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x8064409364538692609263729052605292a1 box17503_10_gram1316_run32_eq (box17503_10_gram1316_run40_eq)))))

def box17503_10_gram1316 : Tree 11 := .close 41 0x8064409364538692609263729052605292a19081a2717261a251725182316521502121306120321032a8659882a582956194605275a154a192a1a25121a095a853a891a851a850a8a28584a140a1a381a081
private theorem box17503_10_gram1316_checked : box17503_10_gram1316.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1314_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1316_run (by decide +kernel)

def box17503_10_gram1314 : Tree 11 := .split 17 0x829592a1a2858295619475a14381a25164a995a851a8718387a184a192a1a251a941 8 10 (-92480997350719) box17503_10_gram1315 box17503_10_gram1316
private theorem box17503_10_gram1314_checked : box17503_10_gram1314.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1313_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1314_run box17503_10_gram1314_left_eq box17503_10_gram1314_right_eq box17503_10_gram1315_checked box17503_10_gram1316_checked

private def box17503_10_gram1317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1313_right.bind (run row17503Orientation.signs 8 0xa291a251a941a241923191802130321032a8429682a58295905292a1a251213064a995a85198329592a350439381a251a94195a853a891a851a891a451a440a1a381a081a941))).map Grid.toRows)
private def box17503_10_gram1317_run0 : Option (Grid 11) := box17503_10_gram1317_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1317_run0_eq : (box17503_10_gram1313_right.bind (run row17503Orientation.signs 8 0xa291a251a941a241923191802130321032a8429682a58295905292a1a251213064a995a85198329592a350439381a251a94195a853a891a851a891a451a440a1a381a081a941)) = box17503_10_gram1317_run0 := by decide +kernel

private def box17503_10_gram1317_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1317_run0.bind (run row17503Orientation.signs 8 0xa291a251a941a241923191802130321032a8429682a58295905292a1a251213064a995a85198329592a350439381a251a94195a853a8))).map Grid.toRows)
private def box17503_10_gram1317_run8 : Option (Grid 11) := box17503_10_gram1317_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1317_run8_eq : (box17503_10_gram1317_run0.bind (run row17503Orientation.signs 8 0xa291a251a941a241923191802130321032a8429682a58295905292a1a251213064a995a85198329592a350439381a251a94195a853a8)) = box17503_10_gram1317_run8 := by decide +kernel

private def box17503_10_gram1317_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1317_run8.bind (run row17503Orientation.signs 8 0xa291a251a941a241923191802130321032a8429682a58295905292a1a251213064a995a85198))).map Grid.toRows)
private def box17503_10_gram1317_run16 : Option (Grid 11) := box17503_10_gram1317_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1317_run16_eq : (box17503_10_gram1317_run8.bind (run row17503Orientation.signs 8 0xa291a251a941a241923191802130321032a8429682a58295905292a1a251213064a995a85198)) = box17503_10_gram1317_run16 := by decide +kernel

private def box17503_10_gram1317_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1317_run16.bind (run row17503Orientation.signs 8 0xa291a251a941a241923191802130321032a8429682a5))).map Grid.toRows)
private def box17503_10_gram1317_run24 : Option (Grid 11) := box17503_10_gram1317_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1317_run24_eq : (box17503_10_gram1317_run16.bind (run row17503Orientation.signs 8 0xa291a251a941a241923191802130321032a8429682a5)) = box17503_10_gram1317_run24 := by decide +kernel

private def box17503_10_gram1317_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1317_run24.bind (run row17503Orientation.signs 3 0xa291a251a941))).map Grid.toRows)
private def box17503_10_gram1317_run32 : Option (Grid 11) := box17503_10_gram1317_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1317_run32_eq : (box17503_10_gram1317_run24.bind (run row17503Orientation.signs 3 0xa291a251a941)) = box17503_10_gram1317_run32 := by decide +kernel

private theorem box17503_10_gram1317_run : box17503_10_gram1313_right.bind (run row17503Orientation.signs 35 0xa291a251a941a241923191802130321032a8429682a58295905292a1a251213064a995a85198329592a350439381a251a94195a853a891a851a891a451a440a1a381a081a941) = box17503_10_gram1317_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa291a251a941a241923191802130321032a8429682a58295905292a1a251213064a995a85198329592a350439381a251a94195a853a891a851a891a451a440a1a381a081a941 box17503_10_gram1317_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa291a251a941a241923191802130321032a8429682a58295905292a1a251213064a995a85198329592a350439381a251a94195a853a8 box17503_10_gram1317_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa291a251a941a241923191802130321032a8429682a58295905292a1a251213064a995a85198 box17503_10_gram1317_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa291a251a941a241923191802130321032a8429682a5 box17503_10_gram1317_run24_eq (box17503_10_gram1317_run32_eq))))

def box17503_10_gram1317 : Tree 11 := .close 35 0xa291a251a941a241923191802130321032a8429682a58295905292a1a251213064a995a85198329592a350439381a251a94195a853a891a851a891a451a440a1a381a081a941
private theorem box17503_10_gram1317_checked : box17503_10_gram1317.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1313_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1317_run (by decide +kernel)

def box17503_10_gram1313 : Tree 11 := .split 10 0x5198938195a891a89543a9819381438184318031 1 10 (142582292553344) box17503_10_gram1314 box17503_10_gram1317
private theorem box17503_10_gram1313_checked : box17503_10_gram1313.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1309_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1313_run box17503_10_gram1313_left_eq box17503_10_gram1313_right_eq box17503_10_gram1314_checked box17503_10_gram1317_checked

def box17503_10_gram1309 : Tree 11 := .split 8 0x903154a1938153a891a851a8a981a381 1 8 (162490318342379) box17503_10_gram1310 box17503_10_gram1313
private theorem box17503_10_gram1309_checked : box17503_10_gram1309.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1308_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1309_run box17503_10_gram1309_left_eq box17503_10_gram1309_right_eq box17503_10_gram1310_checked box17503_10_gram1313_checked

private def box17503_10_gram1318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1308_right.bind (run row17503Orientation.signs 4 0x90319381a94191a8))).map Grid.toRows)
private def box17503_10_gram1318_run0 : Option (Grid 11) := box17503_10_gram1318_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1318_run0_eq : (box17503_10_gram1308_right.bind (run row17503Orientation.signs 4 0x90319381a94191a8)) = box17503_10_gram1318_run0 := by decide +kernel

private theorem box17503_10_gram1318_run : box17503_10_gram1308_right.bind (run row17503Orientation.signs 4 0x90319381a94191a8) = box17503_10_gram1318_run0 :=
  box17503_10_gram1318_run0_eq

private def box17503_10_gram1318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1318_run0 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram1318_left : Option (Grid 11) := box17503_10_gram1318_leftRows.map Grid.ofRows
private theorem box17503_10_gram1318_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1318_run0 0 0 1 8 (162490318342379) false = box17503_10_gram1318_left := by decide +kernel

private def box17503_10_gram1318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1318_run0 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram1318_right : Option (Grid 11) := box17503_10_gram1318_rightRows.map Grid.ofRows
private theorem box17503_10_gram1318_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1318_run0 0 0 1 8 (162490318342379) true = box17503_10_gram1318_right := by decide +kernel

private def box17503_10_gram1319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1318_left.bind (run row17503Orientation.signs 8 0x8094409390a2a09292a190814081a251213032a993a85198a941918032109052a285928582a021a095a8a285a94382a093a8a943954354a14381a25153a851a850a884a1a3819381a08190818031))).map Grid.toRows)
private def box17503_10_gram1319_run0 : Option (Grid 11) := box17503_10_gram1319_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1319_run0_eq : (box17503_10_gram1318_left.bind (run row17503Orientation.signs 8 0x8094409390a2a09292a190814081a251213032a993a85198a941918032109052a285928582a021a095a8a285a94382a093a8a943954354a14381a25153a851a850a884a1a3819381a08190818031)) = box17503_10_gram1319_run0 := by decide +kernel

private def box17503_10_gram1319_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1319_run0.bind (run row17503Orientation.signs 8 0x8094409390a2a09292a190814081a251213032a993a85198a941918032109052a285928582a021a095a8a285a94382a093a8a943954354a14381a25153a8))).map Grid.toRows)
private def box17503_10_gram1319_run8 : Option (Grid 11) := box17503_10_gram1319_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1319_run8_eq : (box17503_10_gram1319_run0.bind (run row17503Orientation.signs 8 0x8094409390a2a09292a190814081a251213032a993a85198a941918032109052a285928582a021a095a8a285a94382a093a8a943954354a14381a25153a8)) = box17503_10_gram1319_run8 := by decide +kernel

private def box17503_10_gram1319_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1319_run8.bind (run row17503Orientation.signs 8 0x8094409390a2a09292a190814081a251213032a993a85198a941918032109052a285928582a021a095a8a285a943))).map Grid.toRows)
private def box17503_10_gram1319_run16 : Option (Grid 11) := box17503_10_gram1319_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1319_run16_eq : (box17503_10_gram1319_run8.bind (run row17503Orientation.signs 8 0x8094409390a2a09292a190814081a251213032a993a85198a941918032109052a285928582a021a095a8a285a943)) = box17503_10_gram1319_run16 := by decide +kernel

private def box17503_10_gram1319_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1319_run16.bind (run row17503Orientation.signs 8 0x8094409390a2a09292a190814081a251213032a993a85198a94191803210))).map Grid.toRows)
private def box17503_10_gram1319_run24 : Option (Grid 11) := box17503_10_gram1319_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1319_run24_eq : (box17503_10_gram1319_run16.bind (run row17503Orientation.signs 8 0x8094409390a2a09292a190814081a251213032a993a85198a94191803210)) = box17503_10_gram1319_run24 := by decide +kernel

private def box17503_10_gram1319_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1319_run24.bind (run row17503Orientation.signs 7 0x8094409390a2a09292a190814081))).map Grid.toRows)
private def box17503_10_gram1319_run32 : Option (Grid 11) := box17503_10_gram1319_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1319_run32_eq : (box17503_10_gram1319_run24.bind (run row17503Orientation.signs 7 0x8094409390a2a09292a190814081)) = box17503_10_gram1319_run32 := by decide +kernel

private theorem box17503_10_gram1319_run : box17503_10_gram1318_left.bind (run row17503Orientation.signs 39 0x8094409390a2a09292a190814081a251213032a993a85198a941918032109052a285928582a021a095a8a285a94382a093a8a943954354a14381a25153a851a850a884a1a3819381a08190818031) = box17503_10_gram1319_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x8094409390a2a09292a190814081a251213032a993a85198a941918032109052a285928582a021a095a8a285a94382a093a8a943954354a14381a25153a851a850a884a1a3819381a08190818031 box17503_10_gram1319_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x8094409390a2a09292a190814081a251213032a993a85198a941918032109052a285928582a021a095a8a285a94382a093a8a943954354a14381a25153a8 box17503_10_gram1319_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x8094409390a2a09292a190814081a251213032a993a85198a941918032109052a285928582a021a095a8a285a943 box17503_10_gram1319_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x8094409390a2a09292a190814081a251213032a993a85198a94191803210 box17503_10_gram1319_run24_eq (box17503_10_gram1319_run32_eq))))

def box17503_10_gram1319 : Tree 11 := .close 39 0x8094409390a2a09292a190814081a251213032a993a85198a941918032109052a285928582a021a095a8a285a94382a093a8a943954354a14381a25153a851a850a884a1a3819381a08190818031
private theorem box17503_10_gram1319_checked : box17503_10_gram1319.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1318_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1319_run (by decide +kernel)

private def box17503_10_gram1320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1318_right.bind (run row17503Orientation.signs 8 0x954354a19381438153a891a851a884a1a38184318031))).map Grid.toRows)
private def box17503_10_gram1320_run0 : Option (Grid 11) := box17503_10_gram1320_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1320_run0_eq : (box17503_10_gram1318_right.bind (run row17503Orientation.signs 8 0x954354a19381438153a891a851a884a1a38184318031)) = box17503_10_gram1320_run0 := by decide +kernel

private def box17503_10_gram1320_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1320_run0.bind (run row17503Orientation.signs 3 0x954354a19381))).map Grid.toRows)
private def box17503_10_gram1320_run8 : Option (Grid 11) := box17503_10_gram1320_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1320_run8_eq : (box17503_10_gram1320_run0.bind (run row17503Orientation.signs 3 0x954354a19381)) = box17503_10_gram1320_run8 := by decide +kernel

private theorem box17503_10_gram1320_run : box17503_10_gram1318_right.bind (run row17503Orientation.signs 11 0x954354a19381438153a891a851a884a1a38184318031) = box17503_10_gram1320_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x954354a19381438153a891a851a884a1a38184318031 box17503_10_gram1320_run0_eq (box17503_10_gram1320_run8_eq)

private def box17503_10_gram1320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1320_run8 0 0 1 10 (142582292553344) false).map Grid.toRows)
private def box17503_10_gram1320_left : Option (Grid 11) := box17503_10_gram1320_leftRows.map Grid.ofRows
private theorem box17503_10_gram1320_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1320_run8 0 0 1 10 (142582292553344) false = box17503_10_gram1320_left := by decide +kernel

private def box17503_10_gram1320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1320_run8 0 0 1 10 (142582292553344) true).map Grid.toRows)
private def box17503_10_gram1320_right : Option (Grid 11) := box17503_10_gram1320_rightRows.map Grid.ofRows
private theorem box17503_10_gram1320_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1320_run8 0 0 1 10 (142582292553344) true = box17503_10_gram1320_right := by decide +kernel

private def box17503_10_gram1321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1320_left.bind (run row17503Orientation.signs 8 0x321032a82194429392a142a143818490a2802130321082a993a832a842968295a285905292a1a2514251a94191802130321064a995a832a88295a285a943905292a19081a25182a021a095a893a8a9434381a251215093a851a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_10_gram1321_run0 : Option (Grid 11) := box17503_10_gram1321_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1321_run0_eq : (box17503_10_gram1320_left.bind (run row17503Orientation.signs 8 0x321032a82194429392a142a143818490a2802130321082a993a832a842968295a285905292a1a2514251a94191802130321064a995a832a88295a285a943905292a19081a25182a021a095a893a8a9434381a251215093a851a850a8a94384a140a1a381a081)) = box17503_10_gram1321_run0 := by decide +kernel

private def box17503_10_gram1321_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1321_run0.bind (run row17503Orientation.signs 8 0x321032a82194429392a142a143818490a2802130321082a993a832a842968295a285905292a1a2514251a94191802130321064a995a832a88295a285a943905292a19081a25182a021a095a893a8a9434381a2512150))).map Grid.toRows)
private def box17503_10_gram1321_run8 : Option (Grid 11) := box17503_10_gram1321_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1321_run8_eq : (box17503_10_gram1321_run0.bind (run row17503Orientation.signs 8 0x321032a82194429392a142a143818490a2802130321082a993a832a842968295a285905292a1a2514251a94191802130321064a995a832a88295a285a943905292a19081a25182a021a095a893a8a9434381a2512150)) = box17503_10_gram1321_run8 := by decide +kernel

private def box17503_10_gram1321_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1321_run8.bind (run row17503Orientation.signs 8 0x321032a82194429392a142a143818490a2802130321082a993a832a842968295a285905292a1a2514251a94191802130321064a995a832a88295a285a943905292a19081a251))).map Grid.toRows)
private def box17503_10_gram1321_run16 : Option (Grid 11) := box17503_10_gram1321_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1321_run16_eq : (box17503_10_gram1321_run8.bind (run row17503Orientation.signs 8 0x321032a82194429392a142a143818490a2802130321082a993a832a842968295a285905292a1a2514251a94191802130321064a995a832a88295a285a943905292a19081a251)) = box17503_10_gram1321_run16 := by decide +kernel

private def box17503_10_gram1321_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1321_run16.bind (run row17503Orientation.signs 8 0x321032a82194429392a142a143818490a2802130321082a993a832a842968295a285905292a1a2514251a94191802130321064a995a8))).map Grid.toRows)
private def box17503_10_gram1321_run24 : Option (Grid 11) := box17503_10_gram1321_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1321_run24_eq : (box17503_10_gram1321_run16.bind (run row17503Orientation.signs 8 0x321032a82194429392a142a143818490a2802130321082a993a832a842968295a285905292a1a2514251a94191802130321064a995a8)) = box17503_10_gram1321_run24 := by decide +kernel

private def box17503_10_gram1321_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1321_run24.bind (run row17503Orientation.signs 8 0x321032a82194429392a142a143818490a2802130321082a993a832a842968295a285905292a1))).map Grid.toRows)
private def box17503_10_gram1321_run32 : Option (Grid 11) := box17503_10_gram1321_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1321_run32_eq : (box17503_10_gram1321_run24.bind (run row17503Orientation.signs 8 0x321032a82194429392a142a143818490a2802130321082a993a832a842968295a285905292a1)) = box17503_10_gram1321_run32 := by decide +kernel

private def box17503_10_gram1321_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1321_run32.bind (run row17503Orientation.signs 8 0x321032a82194429392a142a143818490a28021303210))).map Grid.toRows)
private def box17503_10_gram1321_run40 : Option (Grid 11) := box17503_10_gram1321_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1321_run40_eq : (box17503_10_gram1321_run32.bind (run row17503Orientation.signs 8 0x321032a82194429392a142a143818490a28021303210)) = box17503_10_gram1321_run40 := by decide +kernel

private def box17503_10_gram1321_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1321_run40.bind (run row17503Orientation.signs 3 0x321032a82194))).map Grid.toRows)
private def box17503_10_gram1321_run48 : Option (Grid 11) := box17503_10_gram1321_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1321_run48_eq : (box17503_10_gram1321_run40.bind (run row17503Orientation.signs 3 0x321032a82194)) = box17503_10_gram1321_run48 := by decide +kernel

private theorem box17503_10_gram1321_run : box17503_10_gram1320_left.bind (run row17503Orientation.signs 51 0x321032a82194429392a142a143818490a2802130321082a993a832a842968295a285905292a1a2514251a94191802130321064a995a832a88295a285a943905292a19081a25182a021a095a893a8a9434381a251215093a851a850a8a94384a140a1a381a081) = box17503_10_gram1321_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x321032a82194429392a142a143818490a2802130321082a993a832a842968295a285905292a1a2514251a94191802130321064a995a832a88295a285a943905292a19081a25182a021a095a893a8a9434381a251215093a851a850a8a94384a140a1a381a081 box17503_10_gram1321_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x321032a82194429392a142a143818490a2802130321082a993a832a842968295a285905292a1a2514251a94191802130321064a995a832a88295a285a943905292a19081a25182a021a095a893a8a9434381a2512150 box17503_10_gram1321_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x321032a82194429392a142a143818490a2802130321082a993a832a842968295a285905292a1a2514251a94191802130321064a995a832a88295a285a943905292a19081a251 box17503_10_gram1321_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x321032a82194429392a142a143818490a2802130321082a993a832a842968295a285905292a1a2514251a94191802130321064a995a8 box17503_10_gram1321_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x321032a82194429392a142a143818490a2802130321082a993a832a842968295a285905292a1 box17503_10_gram1321_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a82194429392a142a143818490a28021303210 box17503_10_gram1321_run40_eq (box17503_10_gram1321_run48_eq))))))

def box17503_10_gram1321 : Tree 11 := .close 51 0x321032a82194429392a142a143818490a2802130321082a993a832a842968295a285905292a1a2514251a94191802130321064a995a832a88295a285a943905292a19081a25182a021a095a893a8a9434381a251215093a851a850a8a94384a140a1a381a081
private theorem box17503_10_gram1321_checked : box17503_10_gram1321.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1320_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1321_run (by decide +kernel)

private def box17503_10_gram1322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1320_right.bind (run row17503Orientation.signs 8 0xa291a2717261a251a921a280918021306120321082a932a993a89052605292a1a251a94191802130321032a86598509882a58295a2856194905292a19081a2512130321064a995a832a882a58295a285a943a251215095a893a8829591a451a4a94354a192a193814381a251215095a891a851a850a891a451a47183a943504387a184a154a1a381a081))).map Grid.toRows)
private def box17503_10_gram1322_run0 : Option (Grid 11) := box17503_10_gram1322_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1322_run0_eq : (box17503_10_gram1320_right.bind (run row17503Orientation.signs 8 0xa291a2717261a251a921a280918021306120321082a932a993a89052605292a1a251a94191802130321032a86598509882a58295a2856194905292a19081a2512130321064a995a832a882a58295a285a943a251215095a893a8829591a451a4a94354a192a193814381a251215095a891a851a850a891a451a47183a943504387a184a154a1a381a081)) = box17503_10_gram1322_run0 := by decide +kernel

private def box17503_10_gram1322_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1322_run0.bind (run row17503Orientation.signs 8 0xa291a2717261a251a921a280918021306120321082a932a993a89052605292a1a251a94191802130321032a86598509882a58295a2856194905292a19081a2512130321064a995a832a882a58295a285a943a251215095a893a8829591a451a4a94354a192a193814381a251215095a891a851a850a891a451a4))).map Grid.toRows)
private def box17503_10_gram1322_run8 : Option (Grid 11) := box17503_10_gram1322_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1322_run8_eq : (box17503_10_gram1322_run0.bind (run row17503Orientation.signs 8 0xa291a2717261a251a921a280918021306120321082a932a993a89052605292a1a251a94191802130321032a86598509882a58295a2856194905292a19081a2512130321064a995a832a882a58295a285a943a251215095a893a8829591a451a4a94354a192a193814381a251215095a891a851a850a891a451a4)) = box17503_10_gram1322_run8 := by decide +kernel

private def box17503_10_gram1322_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1322_run8.bind (run row17503Orientation.signs 8 0xa291a2717261a251a921a280918021306120321082a932a993a89052605292a1a251a94191802130321032a86598509882a58295a2856194905292a19081a2512130321064a995a832a882a58295a285a943a251215095a893a8829591a451a4a94354a192a193814381))).map Grid.toRows)
private def box17503_10_gram1322_run16 : Option (Grid 11) := box17503_10_gram1322_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1322_run16_eq : (box17503_10_gram1322_run8.bind (run row17503Orientation.signs 8 0xa291a2717261a251a921a280918021306120321082a932a993a89052605292a1a251a94191802130321032a86598509882a58295a2856194905292a19081a2512130321064a995a832a882a58295a285a943a251215095a893a8829591a451a4a94354a192a193814381)) = box17503_10_gram1322_run16 := by decide +kernel

private def box17503_10_gram1322_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1322_run16.bind (run row17503Orientation.signs 8 0xa291a2717261a251a921a280918021306120321082a932a993a89052605292a1a251a94191802130321032a86598509882a58295a2856194905292a19081a2512130321064a995a832a882a58295a285a943a251215095a893a8))).map Grid.toRows)
private def box17503_10_gram1322_run24 : Option (Grid 11) := box17503_10_gram1322_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1322_run24_eq : (box17503_10_gram1322_run16.bind (run row17503Orientation.signs 8 0xa291a2717261a251a921a280918021306120321082a932a993a89052605292a1a251a94191802130321032a86598509882a58295a2856194905292a19081a2512130321064a995a832a882a58295a285a943a251215095a893a8)) = box17503_10_gram1322_run24 := by decide +kernel

private def box17503_10_gram1322_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1322_run24.bind (run row17503Orientation.signs 8 0xa291a2717261a251a921a280918021306120321082a932a993a89052605292a1a251a94191802130321032a86598509882a58295a2856194905292a19081a2512130321064a995a832a8))).map Grid.toRows)
private def box17503_10_gram1322_run32 : Option (Grid 11) := box17503_10_gram1322_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1322_run32_eq : (box17503_10_gram1322_run24.bind (run row17503Orientation.signs 8 0xa291a2717261a251a921a280918021306120321082a932a993a89052605292a1a251a94191802130321032a86598509882a58295a2856194905292a19081a2512130321064a995a832a8)) = box17503_10_gram1322_run32 := by decide +kernel

private def box17503_10_gram1322_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1322_run32.bind (run row17503Orientation.signs 8 0xa291a2717261a251a921a280918021306120321082a932a993a89052605292a1a251a94191802130321032a86598509882a58295a28561949052))).map Grid.toRows)
private def box17503_10_gram1322_run40 : Option (Grid 11) := box17503_10_gram1322_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1322_run40_eq : (box17503_10_gram1322_run32.bind (run row17503Orientation.signs 8 0xa291a2717261a251a921a280918021306120321082a932a993a89052605292a1a251a94191802130321032a86598509882a58295a28561949052)) = box17503_10_gram1322_run40 := by decide +kernel

private def box17503_10_gram1322_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1322_run40.bind (run row17503Orientation.signs 8 0xa291a2717261a251a921a280918021306120321082a932a993a89052605292a1a251a941918021303210))).map Grid.toRows)
private def box17503_10_gram1322_run48 : Option (Grid 11) := box17503_10_gram1322_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1322_run48_eq : (box17503_10_gram1322_run40.bind (run row17503Orientation.signs 8 0xa291a2717261a251a921a280918021306120321082a932a993a89052605292a1a251a941918021303210)) = box17503_10_gram1322_run48 := by decide +kernel

private def box17503_10_gram1322_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1322_run48.bind (run row17503Orientation.signs 8 0xa291a2717261a251a921a280918021306120321082a932a993a8))).map Grid.toRows)
private def box17503_10_gram1322_run56 : Option (Grid 11) := box17503_10_gram1322_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1322_run56_eq : (box17503_10_gram1322_run48.bind (run row17503Orientation.signs 8 0xa291a2717261a251a921a280918021306120321082a932a993a8)) = box17503_10_gram1322_run56 := by decide +kernel

private def box17503_10_gram1322_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1322_run56.bind (run row17503Orientation.signs 5 0xa291a2717261a251a921))).map Grid.toRows)
private def box17503_10_gram1322_run64 : Option (Grid 11) := box17503_10_gram1322_run64Rows.map Grid.ofRows
private theorem box17503_10_gram1322_run64_eq : (box17503_10_gram1322_run56.bind (run row17503Orientation.signs 5 0xa291a2717261a251a921)) = box17503_10_gram1322_run64 := by decide +kernel

private theorem box17503_10_gram1322_run : box17503_10_gram1320_right.bind (run row17503Orientation.signs 69 0xa291a2717261a251a921a280918021306120321082a932a993a89052605292a1a251a94191802130321032a86598509882a58295a2856194905292a19081a2512130321064a995a832a882a58295a285a943a251215095a893a8829591a451a4a94354a192a193814381a251215095a891a851a850a891a451a47183a943504387a184a154a1a381a081) = box17503_10_gram1322_run64 :=
  run_from_eq row17503Orientation.signs 8 61 0xa291a2717261a251a921a280918021306120321082a932a993a89052605292a1a251a94191802130321032a86598509882a58295a2856194905292a19081a2512130321064a995a832a882a58295a285a943a251215095a893a8829591a451a4a94354a192a193814381a251215095a891a851a850a891a451a47183a943504387a184a154a1a381a081 box17503_10_gram1322_run0_eq (run_from_eq row17503Orientation.signs 8 53 0xa291a2717261a251a921a280918021306120321082a932a993a89052605292a1a251a94191802130321032a86598509882a58295a2856194905292a19081a2512130321064a995a832a882a58295a285a943a251215095a893a8829591a451a4a94354a192a193814381a251215095a891a851a850a891a451a4 box17503_10_gram1322_run8_eq (run_from_eq row17503Orientation.signs 8 45 0xa291a2717261a251a921a280918021306120321082a932a993a89052605292a1a251a94191802130321032a86598509882a58295a2856194905292a19081a2512130321064a995a832a882a58295a285a943a251215095a893a8829591a451a4a94354a192a193814381 box17503_10_gram1322_run16_eq (run_from_eq row17503Orientation.signs 8 37 0xa291a2717261a251a921a280918021306120321082a932a993a89052605292a1a251a94191802130321032a86598509882a58295a2856194905292a19081a2512130321064a995a832a882a58295a285a943a251215095a893a8 box17503_10_gram1322_run24_eq (run_from_eq row17503Orientation.signs 8 29 0xa291a2717261a251a921a280918021306120321082a932a993a89052605292a1a251a94191802130321032a86598509882a58295a2856194905292a19081a2512130321064a995a832a8 box17503_10_gram1322_run32_eq (run_from_eq row17503Orientation.signs 8 21 0xa291a2717261a251a921a280918021306120321082a932a993a89052605292a1a251a94191802130321032a86598509882a58295a28561949052 box17503_10_gram1322_run40_eq (run_from_eq row17503Orientation.signs 8 13 0xa291a2717261a251a921a280918021306120321082a932a993a89052605292a1a251a941918021303210 box17503_10_gram1322_run48_eq (run_from_eq row17503Orientation.signs 8 5 0xa291a2717261a251a921a280918021306120321082a932a993a8 box17503_10_gram1322_run56_eq (box17503_10_gram1322_run64_eq))))))))

def box17503_10_gram1322 : Tree 11 := .close 69 0xa291a2717261a251a921a280918021306120321082a932a993a89052605292a1a251a94191802130321032a86598509882a58295a2856194905292a19081a2512130321064a995a832a882a58295a285a943a251215095a893a8829591a451a4a94354a192a193814381a251215095a891a851a850a891a451a47183a943504387a184a154a1a381a081
private theorem box17503_10_gram1322_checked : box17503_10_gram1322.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1320_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1322_run (by decide +kernel)

def box17503_10_gram1320 : Tree 11 := .split 11 0x954354a19381438153a891a851a884a1a38184318031 1 10 (142582292553344) box17503_10_gram1321 box17503_10_gram1322
private theorem box17503_10_gram1320_checked : box17503_10_gram1320.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1318_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1320_run box17503_10_gram1320_left_eq box17503_10_gram1320_right_eq box17503_10_gram1321_checked box17503_10_gram1322_checked

def box17503_10_gram1318 : Tree 11 := .split 4 0x90319381a94191a8 1 8 (162490318342379) box17503_10_gram1319 box17503_10_gram1320
private theorem box17503_10_gram1318_checked : box17503_10_gram1318.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1308_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1318_run box17503_10_gram1318_left_eq box17503_10_gram1318_right_eq box17503_10_gram1319_checked box17503_10_gram1320_checked

def box17503_10_gram1308 : Tree 11 := .split 2 0x91a451a4 8 10 (-86218335450391) box17503_10_gram1309 box17503_10_gram1318
theorem box17503_10_gram1308_checked : box17503_10_gram1308.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1294_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1308_run box17503_10_gram1308_left_eq box17503_10_gram1308_right_eq box17503_10_gram1309_checked box17503_10_gram1318_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
