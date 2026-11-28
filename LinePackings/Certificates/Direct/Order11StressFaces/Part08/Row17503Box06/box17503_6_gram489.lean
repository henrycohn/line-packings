module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

/-! # Gram checks for row 17503 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_6_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram488_left.bind (run row17503Orientation.signs 3 0x82a5a28582a5))).map Grid.toRows)
private def box17503_6_gram489_run0 : Option (Grid 11) := box17503_6_gram489_run0Rows.map Grid.ofRows
private theorem box17503_6_gram489_run0_eq : (box17503_6_gram488_left.bind (run row17503Orientation.signs 3 0x82a5a28582a5)) = box17503_6_gram489_run0 := by decide +kernel

private theorem box17503_6_gram489_run : box17503_6_gram488_left.bind (run row17503Orientation.signs 3 0x82a5a28582a5) = box17503_6_gram489_run0 :=
  box17503_6_gram489_run0_eq

private def box17503_6_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram489_run0 0 0 1 8 (147939440568982) false).map Grid.toRows)
private def box17503_6_gram489_left : Option (Grid 11) := box17503_6_gram489_leftRows.map Grid.ofRows
private theorem box17503_6_gram489_left_eq : splitChild? row17503Orientation.signs box17503_6_gram489_run0 0 0 1 8 (147939440568982) false = box17503_6_gram489_left := by decide +kernel

private def box17503_6_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram489_run0 0 0 1 8 (147939440568982) true).map Grid.toRows)
private def box17503_6_gram489_right : Option (Grid 11) := box17503_6_gram489_rightRows.map Grid.ofRows
private theorem box17503_6_gram489_right_eq : splitChild? row17503Orientation.signs box17503_6_gram489_run0 0 0 1 8 (147939440568982) true = box17503_6_gram489_right := by decide +kernel

private theorem box17503_6_gram490_run : box17503_6_gram489_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram489_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram489_left

private def box17503_6_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram489_left 0 0 1 10 (120908491555488) false).map Grid.toRows)
private def box17503_6_gram490_left : Option (Grid 11) := box17503_6_gram490_leftRows.map Grid.ofRows
private theorem box17503_6_gram490_left_eq : splitChild? row17503Orientation.signs box17503_6_gram489_left 0 0 1 10 (120908491555488) false = box17503_6_gram490_left := by decide +kernel

private def box17503_6_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram489_left 0 0 1 10 (120908491555488) true).map Grid.toRows)
private def box17503_6_gram490_right : Option (Grid 11) := box17503_6_gram490_rightRows.map Grid.ofRows
private theorem box17503_6_gram490_right_eq : splitChild? row17503Orientation.signs box17503_6_gram489_left 0 0 1 10 (120908491555488) true = box17503_6_gram490_right := by decide +kernel

private theorem box17503_6_gram491_run : box17503_6_gram490_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram490_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram490_left

private def box17503_6_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram490_left 0 0 8 10 (-171787356780043) false).map Grid.toRows)
private def box17503_6_gram491_left : Option (Grid 11) := box17503_6_gram491_leftRows.map Grid.ofRows
private theorem box17503_6_gram491_left_eq : splitChild? row17503Orientation.signs box17503_6_gram490_left 0 0 8 10 (-171787356780043) false = box17503_6_gram491_left := by decide +kernel

private def box17503_6_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram490_left 0 0 8 10 (-171787356780043) true).map Grid.toRows)
private def box17503_6_gram491_right : Option (Grid 11) := box17503_6_gram491_rightRows.map Grid.ofRows
private theorem box17503_6_gram491_right_eq : splitChild? row17503Orientation.signs box17503_6_gram490_left 0 0 8 10 (-171787356780043) true = box17503_6_gram491_right := by decide +kernel

private def box17503_6_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram491_left.bind (run row17503Orientation.signs 5 0xa38553a891a884a1a981))).map Grid.toRows)
private def box17503_6_gram492_run0 : Option (Grid 11) := box17503_6_gram492_run0Rows.map Grid.ofRows
private theorem box17503_6_gram492_run0_eq : (box17503_6_gram491_left.bind (run row17503Orientation.signs 5 0xa38553a891a884a1a981)) = box17503_6_gram492_run0 := by decide +kernel

private theorem box17503_6_gram492_run : box17503_6_gram491_left.bind (run row17503Orientation.signs 5 0xa38553a891a884a1a981) = box17503_6_gram492_run0 :=
  box17503_6_gram492_run0_eq

private def box17503_6_gram492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram492_run0 0 0 1 8 (123295766157314) false).map Grid.toRows)
private def box17503_6_gram492_left : Option (Grid 11) := box17503_6_gram492_leftRows.map Grid.ofRows
private theorem box17503_6_gram492_left_eq : splitChild? row17503Orientation.signs box17503_6_gram492_run0 0 0 1 8 (123295766157314) false = box17503_6_gram492_left := by decide +kernel

private def box17503_6_gram492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram492_run0 0 0 1 8 (123295766157314) true).map Grid.toRows)
private def box17503_6_gram492_right : Option (Grid 11) := box17503_6_gram492_rightRows.map Grid.ofRows
private theorem box17503_6_gram492_right_eq : splitChild? row17503Orientation.signs box17503_6_gram492_run0 0 0 1 8 (123295766157314) true = box17503_6_gram492_right := by decide +kernel

private def box17503_6_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram492_left.bind (run row17503Orientation.signs 8 0x2176619461a964a791a2a69292a172a1a980218082a5a28590818231321074a190a121807483908387a184a193814381a0818031))).map Grid.toRows)
private def box17503_6_gram493_run0 : Option (Grid 11) := box17503_6_gram493_run0Rows.map Grid.ofRows
private theorem box17503_6_gram493_run0_eq : (box17503_6_gram492_left.bind (run row17503Orientation.signs 8 0x2176619461a964a791a2a69292a172a1a980218082a5a28590818231321074a190a121807483908387a184a193814381a0818031)) = box17503_6_gram493_run0 := by decide +kernel

private def box17503_6_gram493_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram493_run0.bind (run row17503Orientation.signs 8 0x2176619461a964a791a2a69292a172a1a980218082a5a28590818231321074a190a12180))).map Grid.toRows)
private def box17503_6_gram493_run8 : Option (Grid 11) := box17503_6_gram493_run8Rows.map Grid.ofRows
private theorem box17503_6_gram493_run8_eq : (box17503_6_gram493_run0.bind (run row17503Orientation.signs 8 0x2176619461a964a791a2a69292a172a1a980218082a5a28590818231321074a190a12180)) = box17503_6_gram493_run8 := by decide +kernel

private def box17503_6_gram493_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram493_run8.bind (run row17503Orientation.signs 8 0x2176619461a964a791a2a69292a172a1a9802180))).map Grid.toRows)
private def box17503_6_gram493_run16 : Option (Grid 11) := box17503_6_gram493_run16Rows.map Grid.ofRows
private theorem box17503_6_gram493_run16_eq : (box17503_6_gram493_run8.bind (run row17503Orientation.signs 8 0x2176619461a964a791a2a69292a172a1a9802180)) = box17503_6_gram493_run16 := by decide +kernel

private def box17503_6_gram493_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram493_run16.bind (run row17503Orientation.signs 2 0x21766194))).map Grid.toRows)
private def box17503_6_gram493_run24 : Option (Grid 11) := box17503_6_gram493_run24Rows.map Grid.ofRows
private theorem box17503_6_gram493_run24_eq : (box17503_6_gram493_run16.bind (run row17503Orientation.signs 2 0x21766194)) = box17503_6_gram493_run24 := by decide +kernel

private theorem box17503_6_gram493_run : box17503_6_gram492_left.bind (run row17503Orientation.signs 26 0x2176619461a964a791a2a69292a172a1a980218082a5a28590818231321074a190a121807483908387a184a193814381a0818031) = box17503_6_gram493_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x2176619461a964a791a2a69292a172a1a980218082a5a28590818231321074a190a121807483908387a184a193814381a0818031 box17503_6_gram493_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x2176619461a964a791a2a69292a172a1a980218082a5a28590818231321074a190a12180 box17503_6_gram493_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x2176619461a964a791a2a69292a172a1a9802180 box17503_6_gram493_run16_eq (box17503_6_gram493_run24_eq)))

def box17503_6_gram493 : Tree 11 := .close 26 0x2176619461a964a791a2a69292a172a1a980218082a5a28590818231321074a190a121807483908387a184a193814381a0818031
private theorem box17503_6_gram493_checked : box17503_6_gram493.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram492_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram493_run (by decide +kernel)

private def box17503_6_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram492_right.bind (run row17503Orientation.signs 8 0xa852a2718261726121a0869061306310a21061a960a990a8a0966052a6716571638061a96194608450436052a671867165716371648061a953a86052a6718671657161a9a385504375a1a67161a953a85198a38595a354a3a67153a8619454a19031403164a961a9a3985198a098a69795a397a1938143819081a371a941903175a853a891a851a8718387a184a1a3818031))).map Grid.toRows)
private def box17503_6_gram494_run0 : Option (Grid 11) := box17503_6_gram494_run0Rows.map Grid.ofRows
private theorem box17503_6_gram494_run0_eq : (box17503_6_gram492_right.bind (run row17503Orientation.signs 8 0xa852a2718261726121a0869061306310a21061a960a990a8a0966052a6716571638061a96194608450436052a671867165716371648061a953a86052a6718671657161a9a385504375a1a67161a953a85198a38595a354a3a67153a8619454a19031403164a961a9a3985198a098a69795a397a1938143819081a371a941903175a853a891a851a8718387a184a1a3818031)) = box17503_6_gram494_run0 := by decide +kernel

private def box17503_6_gram494_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram494_run0.bind (run row17503Orientation.signs 8 0xa852a2718261726121a0869061306310a21061a960a990a8a0966052a6716571638061a96194608450436052a671867165716371648061a953a86052a6718671657161a9a385504375a1a67161a953a85198a38595a354a3a67153a8619454a19031403164a961a9a3985198a098a69795a397a1938143819081a371a941903175a8))).map Grid.toRows)
private def box17503_6_gram494_run8 : Option (Grid 11) := box17503_6_gram494_run8Rows.map Grid.ofRows
private theorem box17503_6_gram494_run8_eq : (box17503_6_gram494_run0.bind (run row17503Orientation.signs 8 0xa852a2718261726121a0869061306310a21061a960a990a8a0966052a6716571638061a96194608450436052a671867165716371648061a953a86052a6718671657161a9a385504375a1a67161a953a85198a38595a354a3a67153a8619454a19031403164a961a9a3985198a098a69795a397a1938143819081a371a941903175a8)) = box17503_6_gram494_run8 := by decide +kernel

private def box17503_6_gram494_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram494_run8.bind (run row17503Orientation.signs 8 0xa852a2718261726121a0869061306310a21061a960a990a8a0966052a6716571638061a96194608450436052a671867165716371648061a953a86052a6718671657161a9a385504375a1a67161a953a85198a38595a354a3a67153a8619454a19031403164a961a9a3985198a098a69795a3))).map Grid.toRows)
private def box17503_6_gram494_run16 : Option (Grid 11) := box17503_6_gram494_run16Rows.map Grid.ofRows
private theorem box17503_6_gram494_run16_eq : (box17503_6_gram494_run8.bind (run row17503Orientation.signs 8 0xa852a2718261726121a0869061306310a21061a960a990a8a0966052a6716571638061a96194608450436052a671867165716371648061a953a86052a6718671657161a9a385504375a1a67161a953a85198a38595a354a3a67153a8619454a19031403164a961a9a3985198a098a69795a3)) = box17503_6_gram494_run16 := by decide +kernel

private def box17503_6_gram494_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram494_run16.bind (run row17503Orientation.signs 8 0xa852a2718261726121a0869061306310a21061a960a990a8a0966052a6716571638061a96194608450436052a671867165716371648061a953a86052a6718671657161a9a385504375a1a67161a953a85198a38595a354a3a67153a8619454a19031))).map Grid.toRows)
private def box17503_6_gram494_run24 : Option (Grid 11) := box17503_6_gram494_run24Rows.map Grid.ofRows
private theorem box17503_6_gram494_run24_eq : (box17503_6_gram494_run16.bind (run row17503Orientation.signs 8 0xa852a2718261726121a0869061306310a21061a960a990a8a0966052a6716571638061a96194608450436052a671867165716371648061a953a86052a6718671657161a9a385504375a1a67161a953a85198a38595a354a3a67153a8619454a19031)) = box17503_6_gram494_run24 := by decide +kernel

private def box17503_6_gram494_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram494_run24.bind (run row17503Orientation.signs 8 0xa852a2718261726121a0869061306310a21061a960a990a8a0966052a6716571638061a96194608450436052a671867165716371648061a953a86052a6718671657161a9a385504375a1a67161a953a85198))).map Grid.toRows)
private def box17503_6_gram494_run32 : Option (Grid 11) := box17503_6_gram494_run32Rows.map Grid.ofRows
private theorem box17503_6_gram494_run32_eq : (box17503_6_gram494_run24.bind (run row17503Orientation.signs 8 0xa852a2718261726121a0869061306310a21061a960a990a8a0966052a6716571638061a96194608450436052a671867165716371648061a953a86052a6718671657161a9a385504375a1a67161a953a85198)) = box17503_6_gram494_run32 := by decide +kernel

private def box17503_6_gram494_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram494_run32.bind (run row17503Orientation.signs 8 0xa852a2718261726121a0869061306310a21061a960a990a8a0966052a6716571638061a96194608450436052a671867165716371648061a953a86052a67186716571))).map Grid.toRows)
private def box17503_6_gram494_run40 : Option (Grid 11) := box17503_6_gram494_run40Rows.map Grid.ofRows
private theorem box17503_6_gram494_run40_eq : (box17503_6_gram494_run32.bind (run row17503Orientation.signs 8 0xa852a2718261726121a0869061306310a21061a960a990a8a0966052a6716571638061a96194608450436052a671867165716371648061a953a86052a67186716571)) = box17503_6_gram494_run40 := by decide +kernel

private def box17503_6_gram494_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram494_run40.bind (run row17503Orientation.signs 8 0xa852a2718261726121a0869061306310a21061a960a990a8a0966052a6716571638061a96194608450436052a67186716571))).map Grid.toRows)
private def box17503_6_gram494_run48 : Option (Grid 11) := box17503_6_gram494_run48Rows.map Grid.ofRows
private theorem box17503_6_gram494_run48_eq : (box17503_6_gram494_run40.bind (run row17503Orientation.signs 8 0xa852a2718261726121a0869061306310a21061a960a990a8a0966052a6716571638061a96194608450436052a67186716571)) = box17503_6_gram494_run48 := by decide +kernel

private def box17503_6_gram494_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram494_run48.bind (run row17503Orientation.signs 8 0xa852a2718261726121a0869061306310a21061a960a990a8a0966052a67165716380))).map Grid.toRows)
private def box17503_6_gram494_run56 : Option (Grid 11) := box17503_6_gram494_run56Rows.map Grid.ofRows
private theorem box17503_6_gram494_run56_eq : (box17503_6_gram494_run48.bind (run row17503Orientation.signs 8 0xa852a2718261726121a0869061306310a21061a960a990a8a0966052a67165716380)) = box17503_6_gram494_run56 := by decide +kernel

private def box17503_6_gram494_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram494_run56.bind (run row17503Orientation.signs 8 0xa852a2718261726121a0869061306310a210))).map Grid.toRows)
private def box17503_6_gram494_run64 : Option (Grid 11) := box17503_6_gram494_run64Rows.map Grid.ofRows
private theorem box17503_6_gram494_run64_eq : (box17503_6_gram494_run56.bind (run row17503Orientation.signs 8 0xa852a2718261726121a0869061306310a210)) = box17503_6_gram494_run64 := by decide +kernel

private def box17503_6_gram494_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram494_run64.bind (run row17503Orientation.signs 1 0xa852))).map Grid.toRows)
private def box17503_6_gram494_run72 : Option (Grid 11) := box17503_6_gram494_run72Rows.map Grid.ofRows
private theorem box17503_6_gram494_run72_eq : (box17503_6_gram494_run64.bind (run row17503Orientation.signs 1 0xa852)) = box17503_6_gram494_run72 := by decide +kernel

private theorem box17503_6_gram494_run : box17503_6_gram492_right.bind (run row17503Orientation.signs 73 0xa852a2718261726121a0869061306310a21061a960a990a8a0966052a6716571638061a96194608450436052a671867165716371648061a953a86052a6718671657161a9a385504375a1a67161a953a85198a38595a354a3a67153a8619454a19031403164a961a9a3985198a098a69795a397a1938143819081a371a941903175a853a891a851a8718387a184a1a3818031) = box17503_6_gram494_run72 :=
  run_from_eq row17503Orientation.signs 8 65 0xa852a2718261726121a0869061306310a21061a960a990a8a0966052a6716571638061a96194608450436052a671867165716371648061a953a86052a6718671657161a9a385504375a1a67161a953a85198a38595a354a3a67153a8619454a19031403164a961a9a3985198a098a69795a397a1938143819081a371a941903175a853a891a851a8718387a184a1a3818031 box17503_6_gram494_run0_eq (run_from_eq row17503Orientation.signs 8 57 0xa852a2718261726121a0869061306310a21061a960a990a8a0966052a6716571638061a96194608450436052a671867165716371648061a953a86052a6718671657161a9a385504375a1a67161a953a85198a38595a354a3a67153a8619454a19031403164a961a9a3985198a098a69795a397a1938143819081a371a941903175a8 box17503_6_gram494_run8_eq (run_from_eq row17503Orientation.signs 8 49 0xa852a2718261726121a0869061306310a21061a960a990a8a0966052a6716571638061a96194608450436052a671867165716371648061a953a86052a6718671657161a9a385504375a1a67161a953a85198a38595a354a3a67153a8619454a19031403164a961a9a3985198a098a69795a3 box17503_6_gram494_run16_eq (run_from_eq row17503Orientation.signs 8 41 0xa852a2718261726121a0869061306310a21061a960a990a8a0966052a6716571638061a96194608450436052a671867165716371648061a953a86052a6718671657161a9a385504375a1a67161a953a85198a38595a354a3a67153a8619454a19031 box17503_6_gram494_run24_eq (run_from_eq row17503Orientation.signs 8 33 0xa852a2718261726121a0869061306310a21061a960a990a8a0966052a6716571638061a96194608450436052a671867165716371648061a953a86052a6718671657161a9a385504375a1a67161a953a85198 box17503_6_gram494_run32_eq (run_from_eq row17503Orientation.signs 8 25 0xa852a2718261726121a0869061306310a21061a960a990a8a0966052a6716571638061a96194608450436052a671867165716371648061a953a86052a67186716571 box17503_6_gram494_run40_eq (run_from_eq row17503Orientation.signs 8 17 0xa852a2718261726121a0869061306310a21061a960a990a8a0966052a6716571638061a96194608450436052a67186716571 box17503_6_gram494_run48_eq (run_from_eq row17503Orientation.signs 8 9 0xa852a2718261726121a0869061306310a21061a960a990a8a0966052a67165716380 box17503_6_gram494_run56_eq (run_from_eq row17503Orientation.signs 8 1 0xa852a2718261726121a0869061306310a210 box17503_6_gram494_run64_eq (box17503_6_gram494_run72_eq)))))))))

def box17503_6_gram494 : Tree 11 := .close 73 0xa852a2718261726121a0869061306310a21061a960a990a8a0966052a6716571638061a96194608450436052a671867165716371648061a953a86052a6718671657161a9a385504375a1a67161a953a85198a38595a354a3a67153a8619454a19031403164a961a9a3985198a098a69795a397a1938143819081a371a941903175a853a891a851a8718387a184a1a3818031
private theorem box17503_6_gram494_checked : box17503_6_gram494.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram492_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram494_run (by decide +kernel)

def box17503_6_gram492 : Tree 11 := .split 5 0xa38553a891a884a1a981 1 8 (123295766157314) box17503_6_gram493 box17503_6_gram494
private theorem box17503_6_gram492_checked : box17503_6_gram492.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram491_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram492_run box17503_6_gram492_left_eq box17503_6_gram492_right_eq box17503_6_gram493_checked box17503_6_gram494_checked

private def box17503_6_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram491_right.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_6_gram495_run0 : Option (Grid 11) := box17503_6_gram495_run0Rows.map Grid.ofRows
private theorem box17503_6_gram495_run0_eq : (box17503_6_gram491_right.bind (run row17503Orientation.signs 1 0xa285)) = box17503_6_gram495_run0 := by decide +kernel

private theorem box17503_6_gram495_run : box17503_6_gram491_right.bind (run row17503Orientation.signs 1 0xa285) = box17503_6_gram495_run0 :=
  box17503_6_gram495_run0_eq

private def box17503_6_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram495_run0 0 0 1 8 (123295766157314) false).map Grid.toRows)
private def box17503_6_gram495_left : Option (Grid 11) := box17503_6_gram495_leftRows.map Grid.ofRows
private theorem box17503_6_gram495_left_eq : splitChild? row17503Orientation.signs box17503_6_gram495_run0 0 0 1 8 (123295766157314) false = box17503_6_gram495_left := by decide +kernel

private def box17503_6_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram495_run0 0 0 1 8 (123295766157314) true).map Grid.toRows)
private def box17503_6_gram495_right : Option (Grid 11) := box17503_6_gram495_rightRows.map Grid.ofRows
private theorem box17503_6_gram495_right_eq : splitChild? row17503Orientation.signs box17503_6_gram495_run0 0 0 1 8 (123295766157314) true = box17503_6_gram495_right := by decide +kernel

private def box17503_6_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram495_left.bind (run row17503Orientation.signs 8 0x21766194718387a291a272a1872164807296a2858692976292a1a9418231218061203210927682a5a28591a272a1a94182312180321082a5a28591a28231218082a5a28582313210218084a1a98140818031))).map Grid.toRows)
private def box17503_6_gram496_run0 : Option (Grid 11) := box17503_6_gram496_run0Rows.map Grid.ofRows
private theorem box17503_6_gram496_run0_eq : (box17503_6_gram495_left.bind (run row17503Orientation.signs 8 0x21766194718387a291a272a1872164807296a2858692976292a1a9418231218061203210927682a5a28591a272a1a94182312180321082a5a28591a28231218082a5a28582313210218084a1a98140818031)) = box17503_6_gram496_run0 := by decide +kernel

private def box17503_6_gram496_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram496_run0.bind (run row17503Orientation.signs 8 0x21766194718387a291a272a1872164807296a2858692976292a1a9418231218061203210927682a5a28591a272a1a94182312180321082a5a28591a28231218082a5))).map Grid.toRows)
private def box17503_6_gram496_run8 : Option (Grid 11) := box17503_6_gram496_run8Rows.map Grid.ofRows
private theorem box17503_6_gram496_run8_eq : (box17503_6_gram496_run0.bind (run row17503Orientation.signs 8 0x21766194718387a291a272a1872164807296a2858692976292a1a9418231218061203210927682a5a28591a272a1a94182312180321082a5a28591a28231218082a5)) = box17503_6_gram496_run8 := by decide +kernel

private def box17503_6_gram496_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram496_run8.bind (run row17503Orientation.signs 8 0x21766194718387a291a272a1872164807296a2858692976292a1a9418231218061203210927682a5a28591a272a1a9418231))).map Grid.toRows)
private def box17503_6_gram496_run16 : Option (Grid 11) := box17503_6_gram496_run16Rows.map Grid.ofRows
private theorem box17503_6_gram496_run16_eq : (box17503_6_gram496_run8.bind (run row17503Orientation.signs 8 0x21766194718387a291a272a1872164807296a2858692976292a1a9418231218061203210927682a5a28591a272a1a9418231)) = box17503_6_gram496_run16 := by decide +kernel

private def box17503_6_gram496_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram496_run16.bind (run row17503Orientation.signs 8 0x21766194718387a291a272a1872164807296a2858692976292a1a941823121806120))).map Grid.toRows)
private def box17503_6_gram496_run24 : Option (Grid 11) := box17503_6_gram496_run24Rows.map Grid.ofRows
private theorem box17503_6_gram496_run24_eq : (box17503_6_gram496_run16.bind (run row17503Orientation.signs 8 0x21766194718387a291a272a1872164807296a2858692976292a1a941823121806120)) = box17503_6_gram496_run24 := by decide +kernel

private def box17503_6_gram496_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram496_run24.bind (run row17503Orientation.signs 8 0x21766194718387a291a272a1872164807296))).map Grid.toRows)
private def box17503_6_gram496_run32 : Option (Grid 11) := box17503_6_gram496_run32Rows.map Grid.ofRows
private theorem box17503_6_gram496_run32_eq : (box17503_6_gram496_run24.bind (run row17503Orientation.signs 8 0x21766194718387a291a272a1872164807296)) = box17503_6_gram496_run32 := by decide +kernel

private def box17503_6_gram496_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram496_run32.bind (run row17503Orientation.signs 1 0x2176))).map Grid.toRows)
private def box17503_6_gram496_run40 : Option (Grid 11) := box17503_6_gram496_run40Rows.map Grid.ofRows
private theorem box17503_6_gram496_run40_eq : (box17503_6_gram496_run32.bind (run row17503Orientation.signs 1 0x2176)) = box17503_6_gram496_run40 := by decide +kernel

private theorem box17503_6_gram496_run : box17503_6_gram495_left.bind (run row17503Orientation.signs 41 0x21766194718387a291a272a1872164807296a2858692976292a1a9418231218061203210927682a5a28591a272a1a94182312180321082a5a28591a28231218082a5a28582313210218084a1a98140818031) = box17503_6_gram496_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x21766194718387a291a272a1872164807296a2858692976292a1a9418231218061203210927682a5a28591a272a1a94182312180321082a5a28591a28231218082a5a28582313210218084a1a98140818031 box17503_6_gram496_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x21766194718387a291a272a1872164807296a2858692976292a1a9418231218061203210927682a5a28591a272a1a94182312180321082a5a28591a28231218082a5 box17503_6_gram496_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x21766194718387a291a272a1872164807296a2858692976292a1a9418231218061203210927682a5a28591a272a1a9418231 box17503_6_gram496_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x21766194718387a291a272a1872164807296a2858692976292a1a941823121806120 box17503_6_gram496_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x21766194718387a291a272a1872164807296 box17503_6_gram496_run32_eq (box17503_6_gram496_run40_eq)))))

def box17503_6_gram496 : Tree 11 := .close 41 0x21766194718387a291a272a1872164807296a2858692976292a1a9418231218061203210927682a5a28591a272a1a94182312180321082a5a28591a28231218082a5a28582313210218084a1a98140818031
private theorem box17503_6_gram496_checked : box17503_6_gram496.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram495_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram496_run (by decide +kernel)

private def box17503_6_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram495_right.bind (run row17503Orientation.signs 6 0x90839381438191a884a18031))).map Grid.toRows)
private def box17503_6_gram497_run0 : Option (Grid 11) := box17503_6_gram497_run0Rows.map Grid.ofRows
private theorem box17503_6_gram497_run0_eq : (box17503_6_gram495_right.bind (run row17503Orientation.signs 6 0x90839381438191a884a18031)) = box17503_6_gram497_run0 := by decide +kernel

private theorem box17503_6_gram497_run : box17503_6_gram495_right.bind (run row17503Orientation.signs 6 0x90839381438191a884a18031) = box17503_6_gram497_run0 :=
  box17503_6_gram497_run0_eq

private def box17503_6_gram497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram497_run0 0 0 1 10 (108188775249349) false).map Grid.toRows)
private def box17503_6_gram497_left : Option (Grid 11) := box17503_6_gram497_leftRows.map Grid.ofRows
private theorem box17503_6_gram497_left_eq : splitChild? row17503Orientation.signs box17503_6_gram497_run0 0 0 1 10 (108188775249349) false = box17503_6_gram497_left := by decide +kernel

private def box17503_6_gram497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram497_run0 0 0 1 10 (108188775249349) true).map Grid.toRows)
private def box17503_6_gram497_right : Option (Grid 11) := box17503_6_gram497_rightRows.map Grid.ofRows
private theorem box17503_6_gram497_right_eq : splitChild? row17503Orientation.signs box17503_6_gram497_run0 0 0 1 10 (108188775249349) true = box17503_6_gram497_right := by decide +kernel

private def box17503_6_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram497_left.bind (run row17503Orientation.signs 3 0x748387a184a1))).map Grid.toRows)
private def box17503_6_gram498_run0 : Option (Grid 11) := box17503_6_gram498_run0Rows.map Grid.ofRows
private theorem box17503_6_gram498_run0_eq : (box17503_6_gram497_left.bind (run row17503Orientation.signs 3 0x748387a184a1)) = box17503_6_gram498_run0 := by decide +kernel

private theorem box17503_6_gram498_run : box17503_6_gram497_left.bind (run row17503Orientation.signs 3 0x748387a184a1) = box17503_6_gram498_run0 :=
  box17503_6_gram498_run0_eq

private def box17503_6_gram498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram498_run0 0 0 8 10 (-159067640473905) false).map Grid.toRows)
private def box17503_6_gram498_left : Option (Grid 11) := box17503_6_gram498_leftRows.map Grid.ofRows
private theorem box17503_6_gram498_left_eq : splitChild? row17503Orientation.signs box17503_6_gram498_run0 0 0 8 10 (-159067640473905) false = box17503_6_gram498_left := by decide +kernel

private def box17503_6_gram498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram498_run0 0 0 8 10 (-159067640473905) true).map Grid.toRows)
private def box17503_6_gram498_right : Option (Grid 11) := box17503_6_gram498_rightRows.map Grid.ofRows
private theorem box17503_6_gram498_right_eq : splitChild? row17503Orientation.signs box17503_6_gram498_run0 0 0 8 10 (-159067640473905) true = box17503_6_gram498_right := by decide +kernel

private def box17503_6_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram498_left.bind (run row17503Orientation.signs 8 0xa385a67475a154a164a7518374a175a853a8a385718387a1a37153a871a474a191a87483718387a190a1a981a381a081))).map Grid.toRows)
private def box17503_6_gram499_run0 : Option (Grid 11) := box17503_6_gram499_run0Rows.map Grid.ofRows
private theorem box17503_6_gram499_run0_eq : (box17503_6_gram498_left.bind (run row17503Orientation.signs 8 0xa385a67475a154a164a7518374a175a853a8a385718387a1a37153a871a474a191a87483718387a190a1a981a381a081)) = box17503_6_gram499_run0 := by decide +kernel

private def box17503_6_gram499_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram499_run0.bind (run row17503Orientation.signs 8 0xa385a67475a154a164a7518374a175a853a8a385718387a1a37153a871a474a1))).map Grid.toRows)
private def box17503_6_gram499_run8 : Option (Grid 11) := box17503_6_gram499_run8Rows.map Grid.ofRows
private theorem box17503_6_gram499_run8_eq : (box17503_6_gram499_run0.bind (run row17503Orientation.signs 8 0xa385a67475a154a164a7518374a175a853a8a385718387a1a37153a871a474a1)) = box17503_6_gram499_run8 := by decide +kernel

private def box17503_6_gram499_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram499_run8.bind (run row17503Orientation.signs 8 0xa385a67475a154a164a7518374a175a8))).map Grid.toRows)
private def box17503_6_gram499_run16 : Option (Grid 11) := box17503_6_gram499_run16Rows.map Grid.ofRows
private theorem box17503_6_gram499_run16_eq : (box17503_6_gram499_run8.bind (run row17503Orientation.signs 8 0xa385a67475a154a164a7518374a175a8)) = box17503_6_gram499_run16 := by decide +kernel

private theorem box17503_6_gram499_run : box17503_6_gram498_left.bind (run row17503Orientation.signs 24 0xa385a67475a154a164a7518374a175a853a8a385718387a1a37153a871a474a191a87483718387a190a1a981a381a081) = box17503_6_gram499_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa385a67475a154a164a7518374a175a853a8a385718387a1a37153a871a474a191a87483718387a190a1a981a381a081 box17503_6_gram499_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa385a67475a154a164a7518374a175a853a8a385718387a1a37153a871a474a1 box17503_6_gram499_run8_eq (box17503_6_gram499_run16_eq))

private def box17503_6_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram499_run16 0 0 1 8 (135617603363148) false).map Grid.toRows)
private def box17503_6_gram499_left : Option (Grid 11) := box17503_6_gram499_leftRows.map Grid.ofRows
private theorem box17503_6_gram499_left_eq : splitChild? row17503Orientation.signs box17503_6_gram499_run16 0 0 1 8 (135617603363148) false = box17503_6_gram499_left := by decide +kernel

private def box17503_6_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram499_run16 0 0 1 8 (135617603363148) true).map Grid.toRows)
private def box17503_6_gram499_right : Option (Grid 11) := box17503_6_gram499_rightRows.map Grid.ofRows
private theorem box17503_6_gram499_right_eq : splitChild? row17503Orientation.signs box17503_6_gram499_run16 0 0 1 8 (135617603363148) true = box17503_6_gram499_right := by decide +kernel

private def box17503_6_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram499_left.bind (run row17503Orientation.signs 8 0x715275a1726121808240612051a8519872964296927661949543605254a192a1725142a021a0a98050a8519864a7954397a175a174a154a143814081a04153a851a87183518387a184a1a3819381a081908140818031))).map Grid.toRows)
private def box17503_6_gram500_run0 : Option (Grid 11) := box17503_6_gram500_run0Rows.map Grid.ofRows
private theorem box17503_6_gram500_run0_eq : (box17503_6_gram499_left.bind (run row17503Orientation.signs 8 0x715275a1726121808240612051a8519872964296927661949543605254a192a1725142a021a0a98050a8519864a7954397a175a174a154a143814081a04153a851a87183518387a184a1a3819381a081908140818031)) = box17503_6_gram500_run0 := by decide +kernel

private def box17503_6_gram500_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram500_run0.bind (run row17503Orientation.signs 8 0x715275a1726121808240612051a8519872964296927661949543605254a192a1725142a021a0a98050a8519864a7954397a175a174a154a143814081a04153a851a871835183))).map Grid.toRows)
private def box17503_6_gram500_run8 : Option (Grid 11) := box17503_6_gram500_run8Rows.map Grid.ofRows
private theorem box17503_6_gram500_run8_eq : (box17503_6_gram500_run0.bind (run row17503Orientation.signs 8 0x715275a1726121808240612051a8519872964296927661949543605254a192a1725142a021a0a98050a8519864a7954397a175a174a154a143814081a04153a851a871835183)) = box17503_6_gram500_run8 := by decide +kernel

private def box17503_6_gram500_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram500_run8.bind (run row17503Orientation.signs 8 0x715275a1726121808240612051a8519872964296927661949543605254a192a1725142a021a0a98050a8519864a7954397a175a174a1))).map Grid.toRows)
private def box17503_6_gram500_run16 : Option (Grid 11) := box17503_6_gram500_run16Rows.map Grid.ofRows
private theorem box17503_6_gram500_run16_eq : (box17503_6_gram500_run8.bind (run row17503Orientation.signs 8 0x715275a1726121808240612051a8519872964296927661949543605254a192a1725142a021a0a98050a8519864a7954397a175a174a1)) = box17503_6_gram500_run16 := by decide +kernel

private def box17503_6_gram500_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram500_run16.bind (run row17503Orientation.signs 8 0x715275a1726121808240612051a8519872964296927661949543605254a192a1725142a021a0))).map Grid.toRows)
private def box17503_6_gram500_run24 : Option (Grid 11) := box17503_6_gram500_run24Rows.map Grid.ofRows
private theorem box17503_6_gram500_run24_eq : (box17503_6_gram500_run16.bind (run row17503Orientation.signs 8 0x715275a1726121808240612051a8519872964296927661949543605254a192a1725142a021a0)) = box17503_6_gram500_run24 := by decide +kernel

private def box17503_6_gram500_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram500_run24.bind (run row17503Orientation.signs 8 0x715275a1726121808240612051a85198729642969276))).map Grid.toRows)
private def box17503_6_gram500_run32 : Option (Grid 11) := box17503_6_gram500_run32Rows.map Grid.ofRows
private theorem box17503_6_gram500_run32_eq : (box17503_6_gram500_run24.bind (run row17503Orientation.signs 8 0x715275a1726121808240612051a85198729642969276)) = box17503_6_gram500_run32 := by decide +kernel

private def box17503_6_gram500_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram500_run32.bind (run row17503Orientation.signs 3 0x715275a17261))).map Grid.toRows)
private def box17503_6_gram500_run40 : Option (Grid 11) := box17503_6_gram500_run40Rows.map Grid.ofRows
private theorem box17503_6_gram500_run40_eq : (box17503_6_gram500_run32.bind (run row17503Orientation.signs 3 0x715275a17261)) = box17503_6_gram500_run40 := by decide +kernel

private theorem box17503_6_gram500_run : box17503_6_gram499_left.bind (run row17503Orientation.signs 43 0x715275a1726121808240612051a8519872964296927661949543605254a192a1725142a021a0a98050a8519864a7954397a175a174a154a143814081a04153a851a87183518387a184a1a3819381a081908140818031) = box17503_6_gram500_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x715275a1726121808240612051a8519872964296927661949543605254a192a1725142a021a0a98050a8519864a7954397a175a174a154a143814081a04153a851a87183518387a184a1a3819381a081908140818031 box17503_6_gram500_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x715275a1726121808240612051a8519872964296927661949543605254a192a1725142a021a0a98050a8519864a7954397a175a174a154a143814081a04153a851a871835183 box17503_6_gram500_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x715275a1726121808240612051a8519872964296927661949543605254a192a1725142a021a0a98050a8519864a7954397a175a174a1 box17503_6_gram500_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x715275a1726121808240612051a8519872964296927661949543605254a192a1725142a021a0 box17503_6_gram500_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x715275a1726121808240612051a85198729642969276 box17503_6_gram500_run32_eq (box17503_6_gram500_run40_eq)))))

def box17503_6_gram500 : Tree 11 := .close 43 0x715275a1726121808240612051a8519872964296927661949543605254a192a1725142a021a0a98050a8519864a7954397a175a174a154a143814081a04153a851a87183518387a184a1a3819381a081908140818031
private theorem box17503_6_gram500_checked : box17503_6_gram500.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram499_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram500_run (by decide +kernel)

private def box17503_6_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram499_right.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a19781a6716571703161a991a851a850a8a098619491847183504387a184a1a981a081908140818031))).map Grid.toRows)
private def box17503_6_gram501_run0 : Option (Grid 11) := box17503_6_gram501_run0Rows.map Grid.ofRows
private theorem box17503_6_gram501_run0_eq : (box17503_6_gram499_right.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a19781a6716571703161a991a851a850a8a098619491847183504387a184a1a981a081908140818031)) = box17503_6_gram501_run0 := by decide +kernel

private def box17503_6_gram501_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram501_run0.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a19781a6716571703161a991a851a850a8a098619491847183))).map Grid.toRows)
private def box17503_6_gram501_run8 : Option (Grid 11) := box17503_6_gram501_run8Rows.map Grid.ofRows
private theorem box17503_6_gram501_run8_eq : (box17503_6_gram501_run0.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a19781a6716571703161a991a851a850a8a098619491847183)) = box17503_6_gram501_run8 := by decide +kernel

private def box17503_6_gram501_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram501_run8.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a19781a67165717031))).map Grid.toRows)
private def box17503_6_gram501_run16 : Option (Grid 11) := box17503_6_gram501_run16Rows.map Grid.ofRows
private theorem box17503_6_gram501_run16_eq : (box17503_6_gram501_run8.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a19781a67165717031)) = box17503_6_gram501_run16 := by decide +kernel

private def box17503_6_gram501_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram501_run16.bind (run row17503Orientation.signs 2 0x10a7a096))).map Grid.toRows)
private def box17503_6_gram501_run24 : Option (Grid 11) := box17503_6_gram501_run24Rows.map Grid.ofRows
private theorem box17503_6_gram501_run24_eq : (box17503_6_gram501_run16.bind (run row17503Orientation.signs 2 0x10a7a096)) = box17503_6_gram501_run24 := by decide +kernel

private theorem box17503_6_gram501_run : box17503_6_gram499_right.bind (run row17503Orientation.signs 26 0x10a7a09670969076605297a19781a6716571703161a991a851a850a8a098619491847183504387a184a1a981a081908140818031) = box17503_6_gram501_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x10a7a09670969076605297a19781a6716571703161a991a851a850a8a098619491847183504387a184a1a981a081908140818031 box17503_6_gram501_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x10a7a09670969076605297a19781a6716571703161a991a851a850a8a098619491847183 box17503_6_gram501_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x10a7a09670969076605297a19781a67165717031 box17503_6_gram501_run16_eq (box17503_6_gram501_run24_eq)))

def box17503_6_gram501 : Tree 11 := .close 26 0x10a7a09670969076605297a19781a6716571703161a991a851a850a8a098619491847183504387a184a1a981a081908140818031
private theorem box17503_6_gram501_checked : box17503_6_gram501.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram499_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram501_run (by decide +kernel)

def box17503_6_gram499 : Tree 11 := .split 24 0xa385a67475a154a164a7518374a175a853a8a385718387a1a37153a871a474a191a87483718387a190a1a981a381a081 1 8 (135617603363148) box17503_6_gram500 box17503_6_gram501
private theorem box17503_6_gram499_checked : box17503_6_gram499.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram498_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram499_run box17503_6_gram499_left_eq box17503_6_gram499_right_eq box17503_6_gram500_checked box17503_6_gram501_checked

private def box17503_6_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram498_right.bind (run row17503Orientation.signs 8 0xa3855043403153a854a151a884a1a381))).map Grid.toRows)
private def box17503_6_gram502_run0 : Option (Grid 11) := box17503_6_gram502_run0Rows.map Grid.ofRows
private theorem box17503_6_gram502_run0_eq : (box17503_6_gram498_right.bind (run row17503Orientation.signs 8 0xa3855043403153a854a151a884a1a381)) = box17503_6_gram502_run0 := by decide +kernel

private theorem box17503_6_gram502_run : box17503_6_gram498_right.bind (run row17503Orientation.signs 8 0xa3855043403153a854a151a884a1a381) = box17503_6_gram502_run0 :=
  box17503_6_gram502_run0_eq

private def box17503_6_gram502_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram502_run0 0 0 1 8 (135617603363148) false).map Grid.toRows)
private def box17503_6_gram502_left : Option (Grid 11) := box17503_6_gram502_leftRows.map Grid.ofRows
private theorem box17503_6_gram502_left_eq : splitChild? row17503Orientation.signs box17503_6_gram502_run0 0 0 1 8 (135617603363148) false = box17503_6_gram502_left := by decide +kernel

private def box17503_6_gram502_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram502_run0 0 0 1 8 (135617603363148) true).map Grid.toRows)
private def box17503_6_gram502_right : Option (Grid 11) := box17503_6_gram502_rightRows.map Grid.ofRows
private theorem box17503_6_gram502_right_eq : splitChild? row17503Orientation.signs box17503_6_gram502_run0 0 0 1 8 (135617603363148) true = box17503_6_gram502_right := by decide +kernel

private def box17503_6_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram502_left.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a172a1a25182a0a9802180215051a850a85183a08153a8a0839083a38193818031))).map Grid.toRows)
private def box17503_6_gram503_run0 : Option (Grid 11) := box17503_6_gram503_run0Rows.map Grid.ofRows
private theorem box17503_6_gram503_run0_eq : (box17503_6_gram502_left.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a172a1a25182a0a9802180215051a850a85183a08153a8a0839083a38193818031)) = box17503_6_gram503_run0 := by decide +kernel

private def box17503_6_gram503_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram503_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a172a1a25182a0a9802180215051a850a8))).map Grid.toRows)
private def box17503_6_gram503_run8 : Option (Grid 11) := box17503_6_gram503_run8Rows.map Grid.ofRows
private theorem box17503_6_gram503_run8_eq : (box17503_6_gram503_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a172a1a25182a0a9802180215051a850a8)) = box17503_6_gram503_run8 := by decide +kernel

private def box17503_6_gram503_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram503_run8.bind (run row17503Orientation.signs 6 0x21a772969276a28597a192a1))).map Grid.toRows)
private def box17503_6_gram503_run16 : Option (Grid 11) := box17503_6_gram503_run16Rows.map Grid.ofRows
private theorem box17503_6_gram503_run16_eq : (box17503_6_gram503_run8.bind (run row17503Orientation.signs 6 0x21a772969276a28597a192a1)) = box17503_6_gram503_run16 := by decide +kernel

private theorem box17503_6_gram503_run : box17503_6_gram502_left.bind (run row17503Orientation.signs 22 0x21a772969276a28597a192a172a1a25182a0a9802180215051a850a85183a08153a8a0839083a38193818031) = box17503_6_gram503_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x21a772969276a28597a192a172a1a25182a0a9802180215051a850a85183a08153a8a0839083a38193818031 box17503_6_gram503_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x21a772969276a28597a192a172a1a25182a0a9802180215051a850a8 box17503_6_gram503_run8_eq (box17503_6_gram503_run16_eq))

def box17503_6_gram503 : Tree 11 := .close 22 0x21a772969276a28597a192a172a1a25182a0a9802180215051a850a85183a08153a8a0839083a38193818031
private theorem box17503_6_gram503_checked : box17503_6_gram503.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram502_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram503_run (by decide +kernel)

private def box17503_6_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram502_right.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130321021a942969276907682a5605292a16571a2517251425121a0612051a850a8519861949543605297a175a154a19781a041703150a8519864a77183954387a174a154a1938143814081a941a041403153a891a851a871a4718387a184a174a190a1a9817481a3814381a0818031))).map Grid.toRows)
private def box17503_6_gram504_run0 : Option (Grid 11) := box17503_6_gram504_run0Rows.map Grid.ofRows
private theorem box17503_6_gram504_run0_eq : (box17503_6_gram502_right.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130321021a942969276907682a5605292a16571a2517251425121a0612051a850a8519861949543605297a175a154a19781a041703150a8519864a77183954387a174a154a1938143814081a941a041403153a891a851a871a4718387a184a174a190a1a9817481a3814381a0818031)) = box17503_6_gram504_run0 := by decide +kernel

private def box17503_6_gram504_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram504_run0.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130321021a942969276907682a5605292a16571a2517251425121a0612051a850a8519861949543605297a175a154a19781a041703150a8519864a77183954387a174a154a1938143814081a941a041403153a891a851a871a4718387a184a1))).map Grid.toRows)
private def box17503_6_gram504_run8 : Option (Grid 11) := box17503_6_gram504_run8Rows.map Grid.ofRows
private theorem box17503_6_gram504_run8_eq : (box17503_6_gram504_run0.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130321021a942969276907682a5605292a16571a2517251425121a0612051a850a8519861949543605297a175a154a19781a041703150a8519864a77183954387a174a154a1938143814081a941a041403153a891a851a871a4718387a184a1)) = box17503_6_gram504_run8 := by decide +kernel

private def box17503_6_gram504_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram504_run8.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130321021a942969276907682a5605292a16571a2517251425121a0612051a850a8519861949543605297a175a154a19781a041703150a8519864a77183954387a174a154a1938143814081a941a041))).map Grid.toRows)
private def box17503_6_gram504_run16 : Option (Grid 11) := box17503_6_gram504_run16Rows.map Grid.ofRows
private theorem box17503_6_gram504_run16_eq : (box17503_6_gram504_run8.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130321021a942969276907682a5605292a16571a2517251425121a0612051a850a8519861949543605297a175a154a19781a041703150a8519864a77183954387a174a154a1938143814081a941a041)) = box17503_6_gram504_run16 := by decide +kernel

private def box17503_6_gram504_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram504_run16.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130321021a942969276907682a5605292a16571a2517251425121a0612051a850a8519861949543605297a175a154a19781a041703150a8519864a771839543))).map Grid.toRows)
private def box17503_6_gram504_run24 : Option (Grid 11) := box17503_6_gram504_run24Rows.map Grid.ofRows
private theorem box17503_6_gram504_run24_eq : (box17503_6_gram504_run16.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130321021a942969276907682a5605292a16571a2517251425121a0612051a850a8519861949543605297a175a154a19781a041703150a8519864a771839543)) = box17503_6_gram504_run24 := by decide +kernel

private def box17503_6_gram504_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram504_run24.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130321021a942969276907682a5605292a16571a2517251425121a0612051a850a8519861949543605297a175a154a1))).map Grid.toRows)
private def box17503_6_gram504_run32 : Option (Grid 11) := box17503_6_gram504_run32Rows.map Grid.ofRows
private theorem box17503_6_gram504_run32_eq : (box17503_6_gram504_run24.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130321021a942969276907682a5605292a16571a2517251425121a0612051a850a8519861949543605297a175a154a1)) = box17503_6_gram504_run32 := by decide +kernel

private def box17503_6_gram504_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram504_run32.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130321021a942969276907682a5605292a16571a2517251425121a0612051a8))).map Grid.toRows)
private def box17503_6_gram504_run40 : Option (Grid 11) := box17503_6_gram504_run40Rows.map Grid.ofRows
private theorem box17503_6_gram504_run40_eq : (box17503_6_gram504_run32.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130321021a942969276907682a5605292a16571a2517251425121a0612051a8)) = box17503_6_gram504_run40 := by decide +kernel

private def box17503_6_gram504_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram504_run40.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130321021a942969276907682a56052))).map Grid.toRows)
private def box17503_6_gram504_run48 : Option (Grid 11) := box17503_6_gram504_run48Rows.map Grid.ofRows
private theorem box17503_6_gram504_run48_eq : (box17503_6_gram504_run40.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130321021a942969276907682a56052)) = box17503_6_gram504_run48 := by decide +kernel

private def box17503_6_gram504_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram504_run48.bind (run row17503Orientation.signs 5 0xa941a921918021808240))).map Grid.toRows)
private def box17503_6_gram504_run56 : Option (Grid 11) := box17503_6_gram504_run56Rows.map Grid.ofRows
private theorem box17503_6_gram504_run56_eq : (box17503_6_gram504_run48.bind (run row17503Orientation.signs 5 0xa941a921918021808240)) = box17503_6_gram504_run56 := by decide +kernel

private theorem box17503_6_gram504_run : box17503_6_gram502_right.bind (run row17503Orientation.signs 61 0xa941a9219180218082402130321021a942969276907682a5605292a16571a2517251425121a0612051a850a8519861949543605297a175a154a19781a041703150a8519864a77183954387a174a154a1938143814081a941a041403153a891a851a871a4718387a184a174a190a1a9817481a3814381a0818031) = box17503_6_gram504_run56 :=
  run_from_eq row17503Orientation.signs 8 53 0xa941a9219180218082402130321021a942969276907682a5605292a16571a2517251425121a0612051a850a8519861949543605297a175a154a19781a041703150a8519864a77183954387a174a154a1938143814081a941a041403153a891a851a871a4718387a184a174a190a1a9817481a3814381a0818031 box17503_6_gram504_run0_eq (run_from_eq row17503Orientation.signs 8 45 0xa941a9219180218082402130321021a942969276907682a5605292a16571a2517251425121a0612051a850a8519861949543605297a175a154a19781a041703150a8519864a77183954387a174a154a1938143814081a941a041403153a891a851a871a4718387a184a1 box17503_6_gram504_run8_eq (run_from_eq row17503Orientation.signs 8 37 0xa941a9219180218082402130321021a942969276907682a5605292a16571a2517251425121a0612051a850a8519861949543605297a175a154a19781a041703150a8519864a77183954387a174a154a1938143814081a941a041 box17503_6_gram504_run16_eq (run_from_eq row17503Orientation.signs 8 29 0xa941a9219180218082402130321021a942969276907682a5605292a16571a2517251425121a0612051a850a8519861949543605297a175a154a19781a041703150a8519864a771839543 box17503_6_gram504_run24_eq (run_from_eq row17503Orientation.signs 8 21 0xa941a9219180218082402130321021a942969276907682a5605292a16571a2517251425121a0612051a850a8519861949543605297a175a154a1 box17503_6_gram504_run32_eq (run_from_eq row17503Orientation.signs 8 13 0xa941a9219180218082402130321021a942969276907682a5605292a16571a2517251425121a0612051a8 box17503_6_gram504_run40_eq (run_from_eq row17503Orientation.signs 8 5 0xa941a9219180218082402130321021a942969276907682a56052 box17503_6_gram504_run48_eq (box17503_6_gram504_run56_eq)))))))

def box17503_6_gram504 : Tree 11 := .close 61 0xa941a9219180218082402130321021a942969276907682a5605292a16571a2517251425121a0612051a850a8519861949543605297a175a154a19781a041703150a8519864a77183954387a174a154a1938143814081a941a041403153a891a851a871a4718387a184a174a190a1a9817481a3814381a0818031
private theorem box17503_6_gram504_checked : box17503_6_gram504.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram502_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram504_run (by decide +kernel)

def box17503_6_gram502 : Tree 11 := .split 8 0xa3855043403153a854a151a884a1a381 1 8 (135617603363148) box17503_6_gram503 box17503_6_gram504
private theorem box17503_6_gram502_checked : box17503_6_gram502.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram498_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram502_run box17503_6_gram502_left_eq box17503_6_gram502_right_eq box17503_6_gram503_checked box17503_6_gram504_checked

def box17503_6_gram498 : Tree 11 := .split 3 0x748387a184a1 8 10 (-159067640473905) box17503_6_gram499 box17503_6_gram502
private theorem box17503_6_gram498_checked : box17503_6_gram498.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram497_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram498_run box17503_6_gram498_left_eq box17503_6_gram498_right_eq box17503_6_gram499_checked box17503_6_gram502_checked

private def box17503_6_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram497_right.bind (run row17503Orientation.signs 8 0xa37164a771a474a19081903191a891a451a47483718387a184a1a081))).map Grid.toRows)
private def box17503_6_gram505_run0 : Option (Grid 11) := box17503_6_gram505_run0Rows.map Grid.ofRows
private theorem box17503_6_gram505_run0_eq : (box17503_6_gram497_right.bind (run row17503Orientation.signs 8 0xa37164a771a474a19081903191a891a451a47483718387a184a1a081)) = box17503_6_gram505_run0 := by decide +kernel

private def box17503_6_gram505_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram505_run0.bind (run row17503Orientation.signs 6 0xa37164a771a474a190819031))).map Grid.toRows)
private def box17503_6_gram505_run8 : Option (Grid 11) := box17503_6_gram505_run8Rows.map Grid.ofRows
private theorem box17503_6_gram505_run8_eq : (box17503_6_gram505_run0.bind (run row17503Orientation.signs 6 0xa37164a771a474a190819031)) = box17503_6_gram505_run8 := by decide +kernel

private theorem box17503_6_gram505_run : box17503_6_gram497_right.bind (run row17503Orientation.signs 14 0xa37164a771a474a19081903191a891a451a47483718387a184a1a081) = box17503_6_gram505_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa37164a771a474a19081903191a891a451a47483718387a184a1a081 box17503_6_gram505_run0_eq (box17503_6_gram505_run8_eq)

private def box17503_6_gram505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram505_run8 0 0 8 10 (-159067640473905) false).map Grid.toRows)
private def box17503_6_gram505_left : Option (Grid 11) := box17503_6_gram505_leftRows.map Grid.ofRows
private theorem box17503_6_gram505_left_eq : splitChild? row17503Orientation.signs box17503_6_gram505_run8 0 0 8 10 (-159067640473905) false = box17503_6_gram505_left := by decide +kernel

private def box17503_6_gram505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram505_run8 0 0 8 10 (-159067640473905) true).map Grid.toRows)
private def box17503_6_gram505_right : Option (Grid 11) := box17503_6_gram505_rightRows.map Grid.ofRows
private theorem box17503_6_gram505_right_eq : splitChild? row17503Orientation.signs box17503_6_gram505_run8 0 0 8 10 (-159067640473905) true = box17503_6_gram505_right := by decide +kernel

private def box17503_6_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram505_left.bind (run row17503Orientation.signs 8 0x7261725121808240427682a5619475a1a27172514251403164a961a95198729695a397a154a193814381a371a94175a853a891a851a8718387a184a192a1a980))).map Grid.toRows)
private def box17503_6_gram506_run0 : Option (Grid 11) := box17503_6_gram506_run0Rows.map Grid.ofRows
private theorem box17503_6_gram506_run0_eq : (box17503_6_gram505_left.bind (run row17503Orientation.signs 8 0x7261725121808240427682a5619475a1a27172514251403164a961a95198729695a397a154a193814381a371a94175a853a891a851a8718387a184a192a1a980)) = box17503_6_gram506_run0 := by decide +kernel

private def box17503_6_gram506_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram506_run0.bind (run row17503Orientation.signs 8 0x7261725121808240427682a5619475a1a27172514251403164a961a95198729695a397a154a193814381a371a94175a8))).map Grid.toRows)
private def box17503_6_gram506_run8 : Option (Grid 11) := box17503_6_gram506_run8Rows.map Grid.ofRows
private theorem box17503_6_gram506_run8_eq : (box17503_6_gram506_run0.bind (run row17503Orientation.signs 8 0x7261725121808240427682a5619475a1a27172514251403164a961a95198729695a397a154a193814381a371a94175a8)) = box17503_6_gram506_run8 := by decide +kernel

private def box17503_6_gram506_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram506_run8.bind (run row17503Orientation.signs 8 0x7261725121808240427682a5619475a1a27172514251403164a961a951987296))).map Grid.toRows)
private def box17503_6_gram506_run16 : Option (Grid 11) := box17503_6_gram506_run16Rows.map Grid.ofRows
private theorem box17503_6_gram506_run16_eq : (box17503_6_gram506_run8.bind (run row17503Orientation.signs 8 0x7261725121808240427682a5619475a1a27172514251403164a961a951987296)) = box17503_6_gram506_run16 := by decide +kernel

private def box17503_6_gram506_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram506_run16.bind (run row17503Orientation.signs 8 0x7261725121808240427682a5619475a1))).map Grid.toRows)
private def box17503_6_gram506_run24 : Option (Grid 11) := box17503_6_gram506_run24Rows.map Grid.ofRows
private theorem box17503_6_gram506_run24_eq : (box17503_6_gram506_run16.bind (run row17503Orientation.signs 8 0x7261725121808240427682a5619475a1)) = box17503_6_gram506_run24 := by decide +kernel

private theorem box17503_6_gram506_run : box17503_6_gram505_left.bind (run row17503Orientation.signs 32 0x7261725121808240427682a5619475a1a27172514251403164a961a95198729695a397a154a193814381a371a94175a853a891a851a8718387a184a192a1a980) = box17503_6_gram506_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x7261725121808240427682a5619475a1a27172514251403164a961a95198729695a397a154a193814381a371a94175a853a891a851a8718387a184a192a1a980 box17503_6_gram506_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x7261725121808240427682a5619475a1a27172514251403164a961a95198729695a397a154a193814381a371a94175a8 box17503_6_gram506_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x7261725121808240427682a5619475a1a27172514251403164a961a951987296 box17503_6_gram506_run16_eq (box17503_6_gram506_run24_eq)))

def box17503_6_gram506 : Tree 11 := .close 32 0x7261725121808240427682a5619475a1a27172514251403164a961a95198729695a397a154a193814381a371a94175a853a891a851a8718387a184a192a1a980
private theorem box17503_6_gram506_checked : box17503_6_gram506.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram505_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram506_run (by decide +kernel)

private def box17503_6_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram505_right.bind (run row17503Orientation.signs 6 0x53a8a385619454a153a851a8))).map Grid.toRows)
private def box17503_6_gram507_run0 : Option (Grid 11) := box17503_6_gram507_run0Rows.map Grid.ofRows
private theorem box17503_6_gram507_run0_eq : (box17503_6_gram505_right.bind (run row17503Orientation.signs 6 0x53a8a385619454a153a851a8)) = box17503_6_gram507_run0 := by decide +kernel

private theorem box17503_6_gram507_run : box17503_6_gram505_right.bind (run row17503Orientation.signs 6 0x53a8a385619454a153a851a8) = box17503_6_gram507_run0 :=
  box17503_6_gram507_run0_eq

private def box17503_6_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram507_run0 0 0 1 8 (135617603363148) false).map Grid.toRows)
private def box17503_6_gram507_left : Option (Grid 11) := box17503_6_gram507_leftRows.map Grid.ofRows
private theorem box17503_6_gram507_left_eq : splitChild? row17503Orientation.signs box17503_6_gram507_run0 0 0 1 8 (135617603363148) false = box17503_6_gram507_left := by decide +kernel

private def box17503_6_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram507_run0 0 0 1 8 (135617603363148) true).map Grid.toRows)
private def box17503_6_gram507_right : Option (Grid 11) := box17503_6_gram507_rightRows.map Grid.ofRows
private theorem box17503_6_gram507_right_eq : splitChild? row17503Orientation.signs box17503_6_gram507_run0 0 0 1 8 (135617603363148) true = box17503_6_gram507_right := by decide +kernel

private def box17503_6_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram507_left.bind (run row17503Orientation.signs 8 0x8690864090766052657161205084605297a175a154a19781a98051a850a85198a09871839543504387a184a193814381a0819081708140818031))).map Grid.toRows)
private def box17503_6_gram508_run0 : Option (Grid 11) := box17503_6_gram508_run0Rows.map Grid.ofRows
private theorem box17503_6_gram508_run0_eq : (box17503_6_gram507_left.bind (run row17503Orientation.signs 8 0x8690864090766052657161205084605297a175a154a19781a98051a850a85198a09871839543504387a184a193814381a0819081708140818031)) = box17503_6_gram508_run0 := by decide +kernel

private def box17503_6_gram508_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram508_run0.bind (run row17503Orientation.signs 8 0x8690864090766052657161205084605297a175a154a19781a98051a850a85198a09871839543504387a1))).map Grid.toRows)
private def box17503_6_gram508_run8 : Option (Grid 11) := box17503_6_gram508_run8Rows.map Grid.ofRows
private theorem box17503_6_gram508_run8_eq : (box17503_6_gram508_run0.bind (run row17503Orientation.signs 8 0x8690864090766052657161205084605297a175a154a19781a98051a850a85198a09871839543504387a1)) = box17503_6_gram508_run8 := by decide +kernel

private def box17503_6_gram508_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram508_run8.bind (run row17503Orientation.signs 8 0x8690864090766052657161205084605297a175a154a19781a980))).map Grid.toRows)
private def box17503_6_gram508_run16 : Option (Grid 11) := box17503_6_gram508_run16Rows.map Grid.ofRows
private theorem box17503_6_gram508_run16_eq : (box17503_6_gram508_run8.bind (run row17503Orientation.signs 8 0x8690864090766052657161205084605297a175a154a19781a980)) = box17503_6_gram508_run16 := by decide +kernel

private def box17503_6_gram508_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram508_run16.bind (run row17503Orientation.signs 5 0x86908640907660526571))).map Grid.toRows)
private def box17503_6_gram508_run24 : Option (Grid 11) := box17503_6_gram508_run24Rows.map Grid.ofRows
private theorem box17503_6_gram508_run24_eq : (box17503_6_gram508_run16.bind (run row17503Orientation.signs 5 0x86908640907660526571)) = box17503_6_gram508_run24 := by decide +kernel

private theorem box17503_6_gram508_run : box17503_6_gram507_left.bind (run row17503Orientation.signs 29 0x8690864090766052657161205084605297a175a154a19781a98051a850a85198a09871839543504387a184a193814381a0819081708140818031) = box17503_6_gram508_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x8690864090766052657161205084605297a175a154a19781a98051a850a85198a09871839543504387a184a193814381a0819081708140818031 box17503_6_gram508_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x8690864090766052657161205084605297a175a154a19781a98051a850a85198a09871839543504387a1 box17503_6_gram508_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x8690864090766052657161205084605297a175a154a19781a980 box17503_6_gram508_run16_eq (box17503_6_gram508_run24_eq)))

def box17503_6_gram508 : Tree 11 := .close 29 0x8690864090766052657161205084605297a175a154a19781a98051a850a85198a09871839543504387a184a193814381a0819081708140818031
private theorem box17503_6_gram508_checked : box17503_6_gram508.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram507_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram508_run (by decide +kernel)

private def box17503_6_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram507_right.bind (run row17503Orientation.signs 8 0x9076605265716120605297a175a19781a941703151a850a85198a09871839543504387a193814381a081908140818031))).map Grid.toRows)
private def box17503_6_gram509_run0 : Option (Grid 11) := box17503_6_gram509_run0Rows.map Grid.ofRows
private theorem box17503_6_gram509_run0_eq : (box17503_6_gram507_right.bind (run row17503Orientation.signs 8 0x9076605265716120605297a175a19781a941703151a850a85198a09871839543504387a193814381a081908140818031)) = box17503_6_gram509_run0 := by decide +kernel

private def box17503_6_gram509_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram509_run0.bind (run row17503Orientation.signs 8 0x9076605265716120605297a175a19781a941703151a850a85198a09871839543))).map Grid.toRows)
private def box17503_6_gram509_run8 : Option (Grid 11) := box17503_6_gram509_run8Rows.map Grid.ofRows
private theorem box17503_6_gram509_run8_eq : (box17503_6_gram509_run0.bind (run row17503Orientation.signs 8 0x9076605265716120605297a175a19781a941703151a850a85198a09871839543)) = box17503_6_gram509_run8 := by decide +kernel

private def box17503_6_gram509_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram509_run8.bind (run row17503Orientation.signs 8 0x9076605265716120605297a175a19781))).map Grid.toRows)
private def box17503_6_gram509_run16 : Option (Grid 11) := box17503_6_gram509_run16Rows.map Grid.ofRows
private theorem box17503_6_gram509_run16_eq : (box17503_6_gram509_run8.bind (run row17503Orientation.signs 8 0x9076605265716120605297a175a19781)) = box17503_6_gram509_run16 := by decide +kernel

private theorem box17503_6_gram509_run : box17503_6_gram507_right.bind (run row17503Orientation.signs 24 0x9076605265716120605297a175a19781a941703151a850a85198a09871839543504387a193814381a081908140818031) = box17503_6_gram509_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x9076605265716120605297a175a19781a941703151a850a85198a09871839543504387a193814381a081908140818031 box17503_6_gram509_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x9076605265716120605297a175a19781a941703151a850a85198a09871839543 box17503_6_gram509_run8_eq (box17503_6_gram509_run16_eq))

def box17503_6_gram509 : Tree 11 := .close 24 0x9076605265716120605297a175a19781a941703151a850a85198a09871839543504387a193814381a081908140818031
private theorem box17503_6_gram509_checked : box17503_6_gram509.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram507_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram509_run (by decide +kernel)

def box17503_6_gram507 : Tree 11 := .split 6 0x53a8a385619454a153a851a8 1 8 (135617603363148) box17503_6_gram508 box17503_6_gram509
private theorem box17503_6_gram507_checked : box17503_6_gram507.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram505_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram507_run box17503_6_gram507_left_eq box17503_6_gram507_right_eq box17503_6_gram508_checked box17503_6_gram509_checked

def box17503_6_gram505 : Tree 11 := .split 14 0xa37164a771a474a19081903191a891a451a47483718387a184a1a081 8 10 (-159067640473905) box17503_6_gram506 box17503_6_gram507
private theorem box17503_6_gram505_checked : box17503_6_gram505.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram497_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram505_run box17503_6_gram505_left_eq box17503_6_gram505_right_eq box17503_6_gram506_checked box17503_6_gram507_checked

def box17503_6_gram497 : Tree 11 := .split 6 0x90839381438191a884a18031 1 10 (108188775249349) box17503_6_gram498 box17503_6_gram505
private theorem box17503_6_gram497_checked : box17503_6_gram497.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram495_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram497_run box17503_6_gram497_left_eq box17503_6_gram497_right_eq box17503_6_gram498_checked box17503_6_gram505_checked

def box17503_6_gram495 : Tree 11 := .split 1 0xa285 1 8 (123295766157314) box17503_6_gram496 box17503_6_gram497
private theorem box17503_6_gram495_checked : box17503_6_gram495.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram491_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram495_run box17503_6_gram495_left_eq box17503_6_gram495_right_eq box17503_6_gram496_checked box17503_6_gram497_checked

def box17503_6_gram491 : Tree 11 := .split 0 0x0 8 10 (-171787356780043) box17503_6_gram492 box17503_6_gram495
private theorem box17503_6_gram491_checked : box17503_6_gram491.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram490_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram491_run box17503_6_gram491_left_eq box17503_6_gram491_right_eq box17503_6_gram492_checked box17503_6_gram495_checked

private def box17503_6_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram490_right.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_6_gram510_run0 : Option (Grid 11) := box17503_6_gram510_run0Rows.map Grid.ofRows
private theorem box17503_6_gram510_run0_eq : (box17503_6_gram490_right.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_6_gram510_run0 := by decide +kernel

private theorem box17503_6_gram510_run : box17503_6_gram490_right.bind (run row17503Orientation.signs 1 0x91a4) = box17503_6_gram510_run0 :=
  box17503_6_gram510_run0_eq

private def box17503_6_gram510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram510_run0 0 0 8 10 (-171787356780043) false).map Grid.toRows)
private def box17503_6_gram510_left : Option (Grid 11) := box17503_6_gram510_leftRows.map Grid.ofRows
private theorem box17503_6_gram510_left_eq : splitChild? row17503Orientation.signs box17503_6_gram510_run0 0 0 8 10 (-171787356780043) false = box17503_6_gram510_left := by decide +kernel

private def box17503_6_gram510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram510_run0 0 0 8 10 (-171787356780043) true).map Grid.toRows)
private def box17503_6_gram510_right : Option (Grid 11) := box17503_6_gram510_rightRows.map Grid.ofRows
private theorem box17503_6_gram510_right_eq : splitChild? row17503Orientation.signs box17503_6_gram510_run0 0 0 8 10 (-171787356780043) true = box17503_6_gram510_right := by decide +kernel

private def box17503_6_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram510_left.bind (run row17503Orientation.signs 5 0x619464a961a9a94191a8))).map Grid.toRows)
private def box17503_6_gram511_run0 : Option (Grid 11) := box17503_6_gram511_run0Rows.map Grid.ofRows
private theorem box17503_6_gram511_run0_eq : (box17503_6_gram510_left.bind (run row17503Orientation.signs 5 0x619464a961a9a94191a8)) = box17503_6_gram511_run0 := by decide +kernel

private theorem box17503_6_gram511_run : box17503_6_gram510_left.bind (run row17503Orientation.signs 5 0x619464a961a9a94191a8) = box17503_6_gram511_run0 :=
  box17503_6_gram511_run0_eq

private def box17503_6_gram511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram511_run0 0 0 1 8 (118817736039223) false).map Grid.toRows)
private def box17503_6_gram511_left : Option (Grid 11) := box17503_6_gram511_leftRows.map Grid.ofRows
private theorem box17503_6_gram511_left_eq : splitChild? row17503Orientation.signs box17503_6_gram511_run0 0 0 1 8 (118817736039223) false = box17503_6_gram511_left := by decide +kernel

private def box17503_6_gram511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram511_run0 0 0 1 8 (118817736039223) true).map Grid.toRows)
private def box17503_6_gram511_right : Option (Grid 11) := box17503_6_gram511_rightRows.map Grid.ofRows
private theorem box17503_6_gram511_right_eq : splitChild? row17503Orientation.signs box17503_6_gram511_run0 0 0 1 8 (118817736039223) true = box17503_6_gram511_right := by decide +kernel

private def box17503_6_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram511_left.bind (run row17503Orientation.signs 8 0xa852a271827172612180718387a18031))).map Grid.toRows)
private def box17503_6_gram512_run0 : Option (Grid 11) := box17503_6_gram512_run0Rows.map Grid.ofRows
private theorem box17503_6_gram512_run0_eq : (box17503_6_gram511_left.bind (run row17503Orientation.signs 8 0xa852a271827172612180718387a18031)) = box17503_6_gram512_run0 := by decide +kernel

private theorem box17503_6_gram512_run : box17503_6_gram511_left.bind (run row17503Orientation.signs 8 0xa852a271827172612180718387a18031) = box17503_6_gram512_run0 :=
  box17503_6_gram512_run0_eq

def box17503_6_gram512 : Tree 11 := .close 8 0xa852a271827172612180718387a18031
private theorem box17503_6_gram512_checked : box17503_6_gram512.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram511_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram512_run (by decide +kernel)

private def box17503_6_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram511_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_6_gram513_run0 : Option (Grid 11) := box17503_6_gram513_run0Rows.map Grid.ofRows
private theorem box17503_6_gram513_run0_eq : (box17503_6_gram511_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_6_gram513_run0 := by decide +kernel

private theorem box17503_6_gram513_run : box17503_6_gram511_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_6_gram513_run0 :=
  box17503_6_gram513_run0_eq

def box17503_6_gram513 : Tree 11 := .close 1 0x91a8
private theorem box17503_6_gram513_checked : box17503_6_gram513.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram511_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram513_run (by decide +kernel)

def box17503_6_gram511 : Tree 11 := .split 5 0x619464a961a9a94191a8 1 8 (118817736039223) box17503_6_gram512 box17503_6_gram513
private theorem box17503_6_gram511_checked : box17503_6_gram511.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram510_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram511_run box17503_6_gram511_left_eq box17503_6_gram511_right_eq box17503_6_gram512_checked box17503_6_gram513_checked

private def box17503_6_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram510_right.bind (run row17503Orientation.signs 5 0x82a5a2859031938191a8))).map Grid.toRows)
private def box17503_6_gram514_run0 : Option (Grid 11) := box17503_6_gram514_run0Rows.map Grid.ofRows
private theorem box17503_6_gram514_run0_eq : (box17503_6_gram510_right.bind (run row17503Orientation.signs 5 0x82a5a2859031938191a8)) = box17503_6_gram514_run0 := by decide +kernel

private theorem box17503_6_gram514_run : box17503_6_gram510_right.bind (run row17503Orientation.signs 5 0x82a5a2859031938191a8) = box17503_6_gram514_run0 :=
  box17503_6_gram514_run0_eq

private def box17503_6_gram514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram514_run0 0 0 1 8 (123295766157314) false).map Grid.toRows)
private def box17503_6_gram514_left : Option (Grid 11) := box17503_6_gram514_leftRows.map Grid.ofRows
private theorem box17503_6_gram514_left_eq : splitChild? row17503Orientation.signs box17503_6_gram514_run0 0 0 1 8 (123295766157314) false = box17503_6_gram514_left := by decide +kernel

private def box17503_6_gram514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram514_run0 0 0 1 8 (123295766157314) true).map Grid.toRows)
private def box17503_6_gram514_right : Option (Grid 11) := box17503_6_gram514_rightRows.map Grid.ofRows
private theorem box17503_6_gram514_right_eq : splitChild? row17503Orientation.signs box17503_6_gram514_run0 0 0 1 8 (123295766157314) true = box17503_6_gram514_right := by decide +kernel

private def box17503_6_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram514_left.bind (run row17503Orientation.signs 8 0xa271726121306120321032a921a9a28561946084718391a29381a94182318721a321648021803210729691a28692976292a172a18231218082a5a28582313210a980218084a1a081908140818031))).map Grid.toRows)
private def box17503_6_gram515_run0 : Option (Grid 11) := box17503_6_gram515_run0Rows.map Grid.ofRows
private theorem box17503_6_gram515_run0_eq : (box17503_6_gram514_left.bind (run row17503Orientation.signs 8 0xa271726121306120321032a921a9a28561946084718391a29381a94182318721a321648021803210729691a28692976292a172a18231218082a5a28582313210a980218084a1a081908140818031)) = box17503_6_gram515_run0 := by decide +kernel

private def box17503_6_gram515_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram515_run0.bind (run row17503Orientation.signs 8 0xa271726121306120321032a921a9a28561946084718391a29381a94182318721a321648021803210729691a28692976292a172a18231218082a5a2858231))).map Grid.toRows)
private def box17503_6_gram515_run8 : Option (Grid 11) := box17503_6_gram515_run8Rows.map Grid.ofRows
private theorem box17503_6_gram515_run8_eq : (box17503_6_gram515_run0.bind (run row17503Orientation.signs 8 0xa271726121306120321032a921a9a28561946084718391a29381a94182318721a321648021803210729691a28692976292a172a18231218082a5a2858231)) = box17503_6_gram515_run8 := by decide +kernel

private def box17503_6_gram515_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram515_run8.bind (run row17503Orientation.signs 8 0xa271726121306120321032a921a9a28561946084718391a29381a94182318721a321648021803210729691a28692))).map Grid.toRows)
private def box17503_6_gram515_run16 : Option (Grid 11) := box17503_6_gram515_run16Rows.map Grid.ofRows
private theorem box17503_6_gram515_run16_eq : (box17503_6_gram515_run8.bind (run row17503Orientation.signs 8 0xa271726121306120321032a921a9a28561946084718391a29381a94182318721a321648021803210729691a28692)) = box17503_6_gram515_run16 := by decide +kernel

private def box17503_6_gram515_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram515_run16.bind (run row17503Orientation.signs 8 0xa271726121306120321032a921a9a28561946084718391a29381a9418231))).map Grid.toRows)
private def box17503_6_gram515_run24 : Option (Grid 11) := box17503_6_gram515_run24Rows.map Grid.ofRows
private theorem box17503_6_gram515_run24_eq : (box17503_6_gram515_run16.bind (run row17503Orientation.signs 8 0xa271726121306120321032a921a9a28561946084718391a29381a9418231)) = box17503_6_gram515_run24 := by decide +kernel

private def box17503_6_gram515_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram515_run24.bind (run row17503Orientation.signs 7 0xa271726121306120321032a921a9))).map Grid.toRows)
private def box17503_6_gram515_run32 : Option (Grid 11) := box17503_6_gram515_run32Rows.map Grid.ofRows
private theorem box17503_6_gram515_run32_eq : (box17503_6_gram515_run24.bind (run row17503Orientation.signs 7 0xa271726121306120321032a921a9)) = box17503_6_gram515_run32 := by decide +kernel

private theorem box17503_6_gram515_run : box17503_6_gram514_left.bind (run row17503Orientation.signs 39 0xa271726121306120321032a921a9a28561946084718391a29381a94182318721a321648021803210729691a28692976292a172a18231218082a5a28582313210a980218084a1a081908140818031) = box17503_6_gram515_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0xa271726121306120321032a921a9a28561946084718391a29381a94182318721a321648021803210729691a28692976292a172a18231218082a5a28582313210a980218084a1a081908140818031 box17503_6_gram515_run0_eq (run_from_eq row17503Orientation.signs 8 23 0xa271726121306120321032a921a9a28561946084718391a29381a94182318721a321648021803210729691a28692976292a172a18231218082a5a2858231 box17503_6_gram515_run8_eq (run_from_eq row17503Orientation.signs 8 15 0xa271726121306120321032a921a9a28561946084718391a29381a94182318721a321648021803210729691a28692 box17503_6_gram515_run16_eq (run_from_eq row17503Orientation.signs 8 7 0xa271726121306120321032a921a9a28561946084718391a29381a9418231 box17503_6_gram515_run24_eq (box17503_6_gram515_run32_eq))))

def box17503_6_gram515 : Tree 11 := .close 39 0xa271726121306120321032a921a9a28561946084718391a29381a94182318721a321648021803210729691a28692976292a172a18231218082a5a28582313210a980218084a1a081908140818031
private theorem box17503_6_gram515_checked : box17503_6_gram515.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram514_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram515_run (by decide +kernel)

private def box17503_6_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram514_right.bind (run row17503Orientation.signs 8 0x5198a385619495a364a953a89381a371a94175a891a8718387a18031))).map Grid.toRows)
private def box17503_6_gram516_run0 : Option (Grid 11) := box17503_6_gram516_run0Rows.map Grid.ofRows
private theorem box17503_6_gram516_run0_eq : (box17503_6_gram514_right.bind (run row17503Orientation.signs 8 0x5198a385619495a364a953a89381a371a94175a891a8718387a18031)) = box17503_6_gram516_run0 := by decide +kernel

private def box17503_6_gram516_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram516_run0.bind (run row17503Orientation.signs 6 0x5198a385619495a364a953a8))).map Grid.toRows)
private def box17503_6_gram516_run8 : Option (Grid 11) := box17503_6_gram516_run8Rows.map Grid.ofRows
private theorem box17503_6_gram516_run8_eq : (box17503_6_gram516_run0.bind (run row17503Orientation.signs 6 0x5198a385619495a364a953a8)) = box17503_6_gram516_run8 := by decide +kernel

private theorem box17503_6_gram516_run : box17503_6_gram514_right.bind (run row17503Orientation.signs 14 0x5198a385619495a364a953a89381a371a94175a891a8718387a18031) = box17503_6_gram516_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x5198a385619495a364a953a89381a371a94175a891a8718387a18031 box17503_6_gram516_run0_eq (box17503_6_gram516_run8_eq)

private def box17503_6_gram516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram516_run8 0 0 1 10 (133628207861626) false).map Grid.toRows)
private def box17503_6_gram516_left : Option (Grid 11) := box17503_6_gram516_leftRows.map Grid.ofRows
private theorem box17503_6_gram516_left_eq : splitChild? row17503Orientation.signs box17503_6_gram516_run8 0 0 1 10 (133628207861626) false = box17503_6_gram516_left := by decide +kernel

private def box17503_6_gram516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram516_run8 0 0 1 10 (133628207861626) true).map Grid.toRows)
private def box17503_6_gram516_right : Option (Grid 11) := box17503_6_gram516_rightRows.map Grid.ofRows
private theorem box17503_6_gram516_right_eq : splitChild? row17503Orientation.signs box17503_6_gram516_run8 0 0 1 10 (133628207861626) true = box17503_6_gram516_right := by decide +kernel

private def box17503_6_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram516_left.bind (run row17503Orientation.signs 8 0x312032a921a99276725197a175a1a941))).map Grid.toRows)
private def box17503_6_gram517_run0 : Option (Grid 11) := box17503_6_gram517_run0Rows.map Grid.ofRows
private theorem box17503_6_gram517_run0_eq : (box17503_6_gram516_left.bind (run row17503Orientation.signs 8 0x312032a921a99276725197a175a1a941)) = box17503_6_gram517_run0 := by decide +kernel

private theorem box17503_6_gram517_run : box17503_6_gram516_left.bind (run row17503Orientation.signs 8 0x312032a921a99276725197a175a1a941) = box17503_6_gram517_run0 :=
  box17503_6_gram517_run0_eq

def box17503_6_gram517 : Tree 11 := .close 8 0x312032a921a99276725197a175a1a941
private theorem box17503_6_gram517_checked : box17503_6_gram517.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram516_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram517_run (by decide +kernel)

private def box17503_6_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram516_right.bind (run row17503Orientation.signs 8 0x90766084605297a18491908186716571703164a961a991a8519891a4508495a3718387a175a184a154a140a1a081a371a941))).map Grid.toRows)
private def box17503_6_gram518_run0 : Option (Grid 11) := box17503_6_gram518_run0Rows.map Grid.ofRows
private theorem box17503_6_gram518_run0_eq : (box17503_6_gram516_right.bind (run row17503Orientation.signs 8 0x90766084605297a18491908186716571703164a961a991a8519891a4508495a3718387a175a184a154a140a1a081a371a941)) = box17503_6_gram518_run0 := by decide +kernel

private def box17503_6_gram518_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram518_run0.bind (run row17503Orientation.signs 8 0x90766084605297a18491908186716571703164a961a991a8519891a4508495a37183))).map Grid.toRows)
private def box17503_6_gram518_run8 : Option (Grid 11) := box17503_6_gram518_run8Rows.map Grid.ofRows
private theorem box17503_6_gram518_run8_eq : (box17503_6_gram518_run0.bind (run row17503Orientation.signs 8 0x90766084605297a18491908186716571703164a961a991a8519891a4508495a37183)) = box17503_6_gram518_run8 := by decide +kernel

private def box17503_6_gram518_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram518_run8.bind (run row17503Orientation.signs 8 0x90766084605297a184919081867165717031))).map Grid.toRows)
private def box17503_6_gram518_run16 : Option (Grid 11) := box17503_6_gram518_run16Rows.map Grid.ofRows
private theorem box17503_6_gram518_run16_eq : (box17503_6_gram518_run8.bind (run row17503Orientation.signs 8 0x90766084605297a184919081867165717031)) = box17503_6_gram518_run16 := by decide +kernel

private def box17503_6_gram518_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram518_run16.bind (run row17503Orientation.signs 1 0x9076))).map Grid.toRows)
private def box17503_6_gram518_run24 : Option (Grid 11) := box17503_6_gram518_run24Rows.map Grid.ofRows
private theorem box17503_6_gram518_run24_eq : (box17503_6_gram518_run16.bind (run row17503Orientation.signs 1 0x9076)) = box17503_6_gram518_run24 := by decide +kernel

private theorem box17503_6_gram518_run : box17503_6_gram516_right.bind (run row17503Orientation.signs 25 0x90766084605297a18491908186716571703164a961a991a8519891a4508495a3718387a175a184a154a140a1a081a371a941) = box17503_6_gram518_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x90766084605297a18491908186716571703164a961a991a8519891a4508495a3718387a175a184a154a140a1a081a371a941 box17503_6_gram518_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x90766084605297a18491908186716571703164a961a991a8519891a4508495a37183 box17503_6_gram518_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x90766084605297a184919081867165717031 box17503_6_gram518_run16_eq (box17503_6_gram518_run24_eq)))

def box17503_6_gram518 : Tree 11 := .close 25 0x90766084605297a18491908186716571703164a961a991a8519891a4508495a3718387a175a184a154a140a1a081a371a941
private theorem box17503_6_gram518_checked : box17503_6_gram518.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram516_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram518_run (by decide +kernel)

def box17503_6_gram516 : Tree 11 := .split 14 0x5198a385619495a364a953a89381a371a94175a891a8718387a18031 1 10 (133628207861626) box17503_6_gram517 box17503_6_gram518
private theorem box17503_6_gram516_checked : box17503_6_gram516.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram514_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram516_run box17503_6_gram516_left_eq box17503_6_gram516_right_eq box17503_6_gram517_checked box17503_6_gram518_checked

def box17503_6_gram514 : Tree 11 := .split 5 0x82a5a2859031938191a8 1 8 (123295766157314) box17503_6_gram515 box17503_6_gram516
private theorem box17503_6_gram514_checked : box17503_6_gram514.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram510_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram514_run box17503_6_gram514_left_eq box17503_6_gram514_right_eq box17503_6_gram515_checked box17503_6_gram516_checked

def box17503_6_gram510 : Tree 11 := .split 1 0x91a4 8 10 (-171787356780043) box17503_6_gram511 box17503_6_gram514
private theorem box17503_6_gram510_checked : box17503_6_gram510.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram490_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram510_run box17503_6_gram510_left_eq box17503_6_gram510_right_eq box17503_6_gram511_checked box17503_6_gram514_checked

def box17503_6_gram490 : Tree 11 := .split 0 0x0 1 10 (120908491555488) box17503_6_gram491 box17503_6_gram510
private theorem box17503_6_gram490_checked : box17503_6_gram490.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram489_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram490_run box17503_6_gram490_left_eq box17503_6_gram490_right_eq box17503_6_gram491_checked box17503_6_gram510_checked

private def box17503_6_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram489_right.bind (run row17503Orientation.signs 4 0x903191a8a0818431))).map Grid.toRows)
private def box17503_6_gram519_run0 : Option (Grid 11) := box17503_6_gram519_run0Rows.map Grid.ofRows
private theorem box17503_6_gram519_run0_eq : (box17503_6_gram489_right.bind (run row17503Orientation.signs 4 0x903191a8a0818431)) = box17503_6_gram519_run0 := by decide +kernel

private theorem box17503_6_gram519_run : box17503_6_gram489_right.bind (run row17503Orientation.signs 4 0x903191a8a0818431) = box17503_6_gram519_run0 :=
  box17503_6_gram519_run0_eq

private def box17503_6_gram519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram519_run0 0 0 1 10 (120908491555488) false).map Grid.toRows)
private def box17503_6_gram519_left : Option (Grid 11) := box17503_6_gram519_leftRows.map Grid.ofRows
private theorem box17503_6_gram519_left_eq : splitChild? row17503Orientation.signs box17503_6_gram519_run0 0 0 1 10 (120908491555488) false = box17503_6_gram519_left := by decide +kernel

private def box17503_6_gram519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram519_run0 0 0 1 10 (120908491555488) true).map Grid.toRows)
private def box17503_6_gram519_right : Option (Grid 11) := box17503_6_gram519_rightRows.map Grid.ofRows
private theorem box17503_6_gram519_right_eq : splitChild? row17503Orientation.signs box17503_6_gram519_run0 0 0 1 10 (120908491555488) true = box17503_6_gram519_right := by decide +kernel

private def box17503_6_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram519_left.bind (run row17503Orientation.signs 3 0x84a190a1a941))).map Grid.toRows)
private def box17503_6_gram520_run0 : Option (Grid 11) := box17503_6_gram520_run0Rows.map Grid.ofRows
private theorem box17503_6_gram520_run0_eq : (box17503_6_gram519_left.bind (run row17503Orientation.signs 3 0x84a190a1a941)) = box17503_6_gram520_run0 := by decide +kernel

private theorem box17503_6_gram520_run : box17503_6_gram519_left.bind (run row17503Orientation.signs 3 0x84a190a1a941) = box17503_6_gram520_run0 :=
  box17503_6_gram520_run0_eq

private def box17503_6_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram520_run0 0 0 8 10 (-171787356780043) false).map Grid.toRows)
private def box17503_6_gram520_left : Option (Grid 11) := box17503_6_gram520_leftRows.map Grid.ofRows
private theorem box17503_6_gram520_left_eq : splitChild? row17503Orientation.signs box17503_6_gram520_run0 0 0 8 10 (-171787356780043) false = box17503_6_gram520_left := by decide +kernel

private def box17503_6_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram520_run0 0 0 8 10 (-171787356780043) true).map Grid.toRows)
private def box17503_6_gram520_right : Option (Grid 11) := box17503_6_gram520_rightRows.map Grid.ofRows
private theorem box17503_6_gram520_right_eq : splitChild? row17503Orientation.signs box17503_6_gram520_run0 0 0 8 10 (-171787356780043) true = box17503_6_gram520_right := by decide +kernel

private def box17503_6_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram520_left.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_6_gram521_run0 : Option (Grid 11) := box17503_6_gram521_run0Rows.map Grid.ofRows
private theorem box17503_6_gram521_run0_eq : (box17503_6_gram520_left.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_6_gram521_run0 := by decide +kernel

private theorem box17503_6_gram521_run : box17503_6_gram520_left.bind (run row17503Orientation.signs 1 0x91a8) = box17503_6_gram521_run0 :=
  box17503_6_gram521_run0_eq

def box17503_6_gram521 : Tree 11 := .close 1 0x91a8
private theorem box17503_6_gram521_checked : box17503_6_gram521.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram520_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram521_run (by decide +kernel)

private def box17503_6_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram520_right.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_6_gram522_run0 : Option (Grid 11) := box17503_6_gram522_run0Rows.map Grid.ofRows
private theorem box17503_6_gram522_run0_eq : (box17503_6_gram520_right.bind (run row17503Orientation.signs 1 0xa285)) = box17503_6_gram522_run0 := by decide +kernel

private theorem box17503_6_gram522_run : box17503_6_gram520_right.bind (run row17503Orientation.signs 1 0xa285) = box17503_6_gram522_run0 :=
  box17503_6_gram522_run0_eq

private def box17503_6_gram522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram522_run0 0 0 1 8 (172583114980650) false).map Grid.toRows)
private def box17503_6_gram522_left : Option (Grid 11) := box17503_6_gram522_leftRows.map Grid.ofRows
private theorem box17503_6_gram522_left_eq : splitChild? row17503Orientation.signs box17503_6_gram522_run0 0 0 1 8 (172583114980650) false = box17503_6_gram522_left := by decide +kernel

private def box17503_6_gram522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram522_run0 0 0 1 8 (172583114980650) true).map Grid.toRows)
private def box17503_6_gram522_right : Option (Grid 11) := box17503_6_gram522_rightRows.map Grid.ofRows
private theorem box17503_6_gram522_right_eq : splitChild? row17503Orientation.signs box17503_6_gram522_run0 0 0 1 8 (172583114980650) true = box17503_6_gram522_right := by decide +kernel

private def box17503_6_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram522_left.bind (run row17503Orientation.signs 8 0x7483718387a193814381a08190818031))).map Grid.toRows)
private def box17503_6_gram523_run0 : Option (Grid 11) := box17503_6_gram523_run0Rows.map Grid.ofRows
private theorem box17503_6_gram523_run0_eq : (box17503_6_gram522_left.bind (run row17503Orientation.signs 8 0x7483718387a193814381a08190818031)) = box17503_6_gram523_run0 := by decide +kernel

private theorem box17503_6_gram523_run : box17503_6_gram522_left.bind (run row17503Orientation.signs 8 0x7483718387a193814381a08190818031) = box17503_6_gram523_run0 :=
  box17503_6_gram523_run0_eq

private def box17503_6_gram523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram523_run0 0 0 1 10 (108188775249349) false).map Grid.toRows)
private def box17503_6_gram523_left : Option (Grid 11) := box17503_6_gram523_leftRows.map Grid.ofRows
private theorem box17503_6_gram523_left_eq : splitChild? row17503Orientation.signs box17503_6_gram523_run0 0 0 1 10 (108188775249349) false = box17503_6_gram523_left := by decide +kernel

private def box17503_6_gram523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram523_run0 0 0 1 10 (108188775249349) true).map Grid.toRows)
private def box17503_6_gram523_right : Option (Grid 11) := box17503_6_gram523_rightRows.map Grid.ofRows
private theorem box17503_6_gram523_right_eq : splitChild? row17503Orientation.signs box17503_6_gram523_run0 0 0 1 10 (108188775249349) true = box17503_6_gram523_right := by decide +kernel

private def box17503_6_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram523_left.bind (run row17503Orientation.signs 8 0x53a8a385619464a774a170a1a371a0414031718397a187a1438171a484a174a140a1a941))).map Grid.toRows)
private def box17503_6_gram524_run0 : Option (Grid 11) := box17503_6_gram524_run0Rows.map Grid.ofRows
private theorem box17503_6_gram524_run0_eq : (box17503_6_gram523_left.bind (run row17503Orientation.signs 8 0x53a8a385619464a774a170a1a371a0414031718397a187a1438171a484a174a140a1a941)) = box17503_6_gram524_run0 := by decide +kernel

private def box17503_6_gram524_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram524_run0.bind (run row17503Orientation.signs 8 0x53a8a385619464a774a170a1a371a04140317183))).map Grid.toRows)
private def box17503_6_gram524_run8 : Option (Grid 11) := box17503_6_gram524_run8Rows.map Grid.ofRows
private theorem box17503_6_gram524_run8_eq : (box17503_6_gram524_run0.bind (run row17503Orientation.signs 8 0x53a8a385619464a774a170a1a371a04140317183)) = box17503_6_gram524_run8 := by decide +kernel

private def box17503_6_gram524_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram524_run8.bind (run row17503Orientation.signs 2 0x53a8a385))).map Grid.toRows)
private def box17503_6_gram524_run16 : Option (Grid 11) := box17503_6_gram524_run16Rows.map Grid.ofRows
private theorem box17503_6_gram524_run16_eq : (box17503_6_gram524_run8.bind (run row17503Orientation.signs 2 0x53a8a385)) = box17503_6_gram524_run16 := by decide +kernel

private theorem box17503_6_gram524_run : box17503_6_gram523_left.bind (run row17503Orientation.signs 18 0x53a8a385619464a774a170a1a371a0414031718397a187a1438171a484a174a140a1a941) = box17503_6_gram524_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x53a8a385619464a774a170a1a371a0414031718397a187a1438171a484a174a140a1a941 box17503_6_gram524_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x53a8a385619464a774a170a1a371a04140317183 box17503_6_gram524_run8_eq (box17503_6_gram524_run16_eq))

private def box17503_6_gram524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram524_run16 0 0 8 10 (-159067640473905) false).map Grid.toRows)
private def box17503_6_gram524_left : Option (Grid 11) := box17503_6_gram524_leftRows.map Grid.ofRows
private theorem box17503_6_gram524_left_eq : splitChild? row17503Orientation.signs box17503_6_gram524_run16 0 0 8 10 (-159067640473905) false = box17503_6_gram524_left := by decide +kernel

private def box17503_6_gram524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram524_run16 0 0 8 10 (-159067640473905) true).map Grid.toRows)
private def box17503_6_gram524_right : Option (Grid 11) := box17503_6_gram524_rightRows.map Grid.ofRows
private theorem box17503_6_gram524_right_eq : splitChild? row17503Orientation.signs box17503_6_gram524_run16 0 0 8 10 (-159067640473905) true = box17503_6_gram524_right := by decide +kernel

private def box17503_6_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram524_left.bind (run row17503Orientation.signs 8 0x9085508490625062605254a192a160a1a6716571a271a041403161a995a8519872969543504397a154a192a193814381a671a94121a0a21061a975a853a891a851a8a697a385718387a184a140a1a381a081))).map Grid.toRows)
private def box17503_6_gram525_run0 : Option (Grid 11) := box17503_6_gram525_run0Rows.map Grid.ofRows
private theorem box17503_6_gram525_run0_eq : (box17503_6_gram524_left.bind (run row17503Orientation.signs 8 0x9085508490625062605254a192a160a1a6716571a271a041403161a995a8519872969543504397a154a192a193814381a671a94121a0a21061a975a853a891a851a8a697a385718387a184a140a1a381a081)) = box17503_6_gram525_run0 := by decide +kernel

private def box17503_6_gram525_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram525_run0.bind (run row17503Orientation.signs 8 0x9085508490625062605254a192a160a1a6716571a271a041403161a995a8519872969543504397a154a192a193814381a671a94121a0a21061a975a853a891a851a8))).map Grid.toRows)
private def box17503_6_gram525_run8 : Option (Grid 11) := box17503_6_gram525_run8Rows.map Grid.ofRows
private theorem box17503_6_gram525_run8_eq : (box17503_6_gram525_run0.bind (run row17503Orientation.signs 8 0x9085508490625062605254a192a160a1a6716571a271a041403161a995a8519872969543504397a154a192a193814381a671a94121a0a21061a975a853a891a851a8)) = box17503_6_gram525_run8 := by decide +kernel

private def box17503_6_gram525_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram525_run8.bind (run row17503Orientation.signs 8 0x9085508490625062605254a192a160a1a6716571a271a041403161a995a8519872969543504397a154a192a193814381a671))).map Grid.toRows)
private def box17503_6_gram525_run16 : Option (Grid 11) := box17503_6_gram525_run16Rows.map Grid.ofRows
private theorem box17503_6_gram525_run16_eq : (box17503_6_gram525_run8.bind (run row17503Orientation.signs 8 0x9085508490625062605254a192a160a1a6716571a271a041403161a995a8519872969543504397a154a192a193814381a671)) = box17503_6_gram525_run16 := by decide +kernel

private def box17503_6_gram525_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram525_run16.bind (run row17503Orientation.signs 8 0x9085508490625062605254a192a160a1a6716571a271a041403161a995a851987296))).map Grid.toRows)
private def box17503_6_gram525_run24 : Option (Grid 11) := box17503_6_gram525_run24Rows.map Grid.ofRows
private theorem box17503_6_gram525_run24_eq : (box17503_6_gram525_run16.bind (run row17503Orientation.signs 8 0x9085508490625062605254a192a160a1a6716571a271a041403161a995a851987296)) = box17503_6_gram525_run24 := by decide +kernel

private def box17503_6_gram525_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram525_run24.bind (run row17503Orientation.signs 8 0x9085508490625062605254a192a160a1a671))).map Grid.toRows)
private def box17503_6_gram525_run32 : Option (Grid 11) := box17503_6_gram525_run32Rows.map Grid.ofRows
private theorem box17503_6_gram525_run32_eq : (box17503_6_gram525_run24.bind (run row17503Orientation.signs 8 0x9085508490625062605254a192a160a1a671)) = box17503_6_gram525_run32 := by decide +kernel

private def box17503_6_gram525_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram525_run32.bind (run row17503Orientation.signs 1 0x9085))).map Grid.toRows)
private def box17503_6_gram525_run40 : Option (Grid 11) := box17503_6_gram525_run40Rows.map Grid.ofRows
private theorem box17503_6_gram525_run40_eq : (box17503_6_gram525_run32.bind (run row17503Orientation.signs 1 0x9085)) = box17503_6_gram525_run40 := by decide +kernel

private theorem box17503_6_gram525_run : box17503_6_gram524_left.bind (run row17503Orientation.signs 41 0x9085508490625062605254a192a160a1a6716571a271a041403161a995a8519872969543504397a154a192a193814381a671a94121a0a21061a975a853a891a851a8a697a385718387a184a140a1a381a081) = box17503_6_gram525_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x9085508490625062605254a192a160a1a6716571a271a041403161a995a8519872969543504397a154a192a193814381a671a94121a0a21061a975a853a891a851a8a697a385718387a184a140a1a381a081 box17503_6_gram525_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x9085508490625062605254a192a160a1a6716571a271a041403161a995a8519872969543504397a154a192a193814381a671a94121a0a21061a975a853a891a851a8 box17503_6_gram525_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x9085508490625062605254a192a160a1a6716571a271a041403161a995a8519872969543504397a154a192a193814381a671 box17503_6_gram525_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x9085508490625062605254a192a160a1a6716571a271a041403161a995a851987296 box17503_6_gram525_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x9085508490625062605254a192a160a1a671 box17503_6_gram525_run32_eq (box17503_6_gram525_run40_eq)))))

def box17503_6_gram525 : Tree 11 := .close 41 0x9085508490625062605254a192a160a1a6716571a271a041403161a995a8519872969543504397a154a192a193814381a671a94121a0a21061a975a853a891a851a8a697a385718387a184a140a1a381a081
private theorem box17503_6_gram525_checked : box17503_6_gram525.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram524_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram525_run (by decide +kernel)

private def box17503_6_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram524_right.bind (run row17503Orientation.signs 8 0x7152726121a06120a21061a9a09690766052a67165716194a67475a164806120519895435043605254a165716120519895435043605275a154a1657151989543504375a154a15198954354a153a85198a385954354a153a851a8))).map Grid.toRows)
private def box17503_6_gram526_run0 : Option (Grid 11) := box17503_6_gram526_run0Rows.map Grid.ofRows
private theorem box17503_6_gram526_run0_eq : (box17503_6_gram524_right.bind (run row17503Orientation.signs 8 0x7152726121a06120a21061a9a09690766052a67165716194a67475a164806120519895435043605254a165716120519895435043605275a154a1657151989543504375a154a15198954354a153a85198a385954354a153a851a8)) = box17503_6_gram526_run0 := by decide +kernel

private def box17503_6_gram526_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram526_run0.bind (run row17503Orientation.signs 8 0x7152726121a06120a21061a9a09690766052a67165716194a67475a164806120519895435043605254a165716120519895435043605275a154a1657151989543504375a154a151989543))).map Grid.toRows)
private def box17503_6_gram526_run8 : Option (Grid 11) := box17503_6_gram526_run8Rows.map Grid.ofRows
private theorem box17503_6_gram526_run8_eq : (box17503_6_gram526_run0.bind (run row17503Orientation.signs 8 0x7152726121a06120a21061a9a09690766052a67165716194a67475a164806120519895435043605254a165716120519895435043605275a154a1657151989543504375a154a151989543)) = box17503_6_gram526_run8 := by decide +kernel

private def box17503_6_gram526_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram526_run8.bind (run row17503Orientation.signs 8 0x7152726121a06120a21061a9a09690766052a67165716194a67475a164806120519895435043605254a165716120519895435043605275a154a1))).map Grid.toRows)
private def box17503_6_gram526_run16 : Option (Grid 11) := box17503_6_gram526_run16Rows.map Grid.ofRows
private theorem box17503_6_gram526_run16_eq : (box17503_6_gram526_run8.bind (run row17503Orientation.signs 8 0x7152726121a06120a21061a9a09690766052a67165716194a67475a164806120519895435043605254a165716120519895435043605275a154a1)) = box17503_6_gram526_run16 := by decide +kernel

private def box17503_6_gram526_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram526_run16.bind (run row17503Orientation.signs 8 0x7152726121a06120a21061a9a09690766052a67165716194a67475a164806120519895435043605254a1))).map Grid.toRows)
private def box17503_6_gram526_run24 : Option (Grid 11) := box17503_6_gram526_run24Rows.map Grid.ofRows
private theorem box17503_6_gram526_run24_eq : (box17503_6_gram526_run16.bind (run row17503Orientation.signs 8 0x7152726121a06120a21061a9a09690766052a67165716194a67475a164806120519895435043605254a1)) = box17503_6_gram526_run24 := by decide +kernel

private def box17503_6_gram526_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram526_run24.bind (run row17503Orientation.signs 8 0x7152726121a06120a21061a9a09690766052a67165716194a674))).map Grid.toRows)
private def box17503_6_gram526_run32 : Option (Grid 11) := box17503_6_gram526_run32Rows.map Grid.ofRows
private theorem box17503_6_gram526_run32_eq : (box17503_6_gram526_run24.bind (run row17503Orientation.signs 8 0x7152726121a06120a21061a9a09690766052a67165716194a674)) = box17503_6_gram526_run32 := by decide +kernel

private def box17503_6_gram526_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram526_run32.bind (run row17503Orientation.signs 5 0x7152726121a06120a210))).map Grid.toRows)
private def box17503_6_gram526_run40 : Option (Grid 11) := box17503_6_gram526_run40Rows.map Grid.ofRows
private theorem box17503_6_gram526_run40_eq : (box17503_6_gram526_run32.bind (run row17503Orientation.signs 5 0x7152726121a06120a210)) = box17503_6_gram526_run40 := by decide +kernel

private theorem box17503_6_gram526_run : box17503_6_gram524_right.bind (run row17503Orientation.signs 45 0x7152726121a06120a21061a9a09690766052a67165716194a67475a164806120519895435043605254a165716120519895435043605275a154a1657151989543504375a154a15198954354a153a85198a385954354a153a851a8) = box17503_6_gram526_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x7152726121a06120a21061a9a09690766052a67165716194a67475a164806120519895435043605254a165716120519895435043605275a154a1657151989543504375a154a15198954354a153a85198a385954354a153a851a8 box17503_6_gram526_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x7152726121a06120a21061a9a09690766052a67165716194a67475a164806120519895435043605254a165716120519895435043605275a154a1657151989543504375a154a151989543 box17503_6_gram526_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x7152726121a06120a21061a9a09690766052a67165716194a67475a164806120519895435043605254a165716120519895435043605275a154a1 box17503_6_gram526_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x7152726121a06120a21061a9a09690766052a67165716194a67475a164806120519895435043605254a1 box17503_6_gram526_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x7152726121a06120a21061a9a09690766052a67165716194a674 box17503_6_gram526_run32_eq (box17503_6_gram526_run40_eq)))))

def box17503_6_gram526 : Tree 11 := .close 45 0x7152726121a06120a21061a9a09690766052a67165716194a67475a164806120519895435043605254a165716120519895435043605275a154a1657151989543504375a154a15198954354a153a85198a385954354a153a851a8
private theorem box17503_6_gram526_checked : box17503_6_gram526.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram524_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram526_run (by decide +kernel)

def box17503_6_gram524 : Tree 11 := .split 18 0x53a8a385619464a774a170a1a371a0414031718397a187a1438171a484a174a140a1a941 8 10 (-159067640473905) box17503_6_gram525 box17503_6_gram526
private theorem box17503_6_gram524_checked : box17503_6_gram524.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram523_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram524_run box17503_6_gram524_left_eq box17503_6_gram524_right_eq box17503_6_gram525_checked box17503_6_gram526_checked

private def box17503_6_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram523_right.bind (run row17503Orientation.signs 8 0x90766084706360528671657163a951986194508475a154a1a671403164a961a995a85198a697619495a397a1938143819081a94153a891a851a864a791a4718387a184a174a1a381))).map Grid.toRows)
private def box17503_6_gram527_run0 : Option (Grid 11) := box17503_6_gram527_run0Rows.map Grid.ofRows
private theorem box17503_6_gram527_run0_eq : (box17503_6_gram523_right.bind (run row17503Orientation.signs 8 0x90766084706360528671657163a951986194508475a154a1a671403164a961a995a85198a697619495a397a1938143819081a94153a891a851a864a791a4718387a184a174a1a381)) = box17503_6_gram527_run0 := by decide +kernel

private def box17503_6_gram527_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram527_run0.bind (run row17503Orientation.signs 8 0x90766084706360528671657163a951986194508475a154a1a671403164a961a995a85198a697619495a397a1938143819081a94153a891a8))).map Grid.toRows)
private def box17503_6_gram527_run8 : Option (Grid 11) := box17503_6_gram527_run8Rows.map Grid.ofRows
private theorem box17503_6_gram527_run8_eq : (box17503_6_gram527_run0.bind (run row17503Orientation.signs 8 0x90766084706360528671657163a951986194508475a154a1a671403164a961a995a85198a697619495a397a1938143819081a94153a891a8)) = box17503_6_gram527_run8 := by decide +kernel

private def box17503_6_gram527_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram527_run8.bind (run row17503Orientation.signs 8 0x90766084706360528671657163a951986194508475a154a1a671403164a961a995a85198a6976194))).map Grid.toRows)
private def box17503_6_gram527_run16 : Option (Grid 11) := box17503_6_gram527_run16Rows.map Grid.ofRows
private theorem box17503_6_gram527_run16_eq : (box17503_6_gram527_run8.bind (run row17503Orientation.signs 8 0x90766084706360528671657163a951986194508475a154a1a671403164a961a995a85198a6976194)) = box17503_6_gram527_run16 := by decide +kernel

private def box17503_6_gram527_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram527_run16.bind (run row17503Orientation.signs 8 0x90766084706360528671657163a951986194508475a154a1))).map Grid.toRows)
private def box17503_6_gram527_run24 : Option (Grid 11) := box17503_6_gram527_run24Rows.map Grid.ofRows
private theorem box17503_6_gram527_run24_eq : (box17503_6_gram527_run16.bind (run row17503Orientation.signs 8 0x90766084706360528671657163a951986194508475a154a1)) = box17503_6_gram527_run24 := by decide +kernel

private def box17503_6_gram527_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram527_run24.bind (run row17503Orientation.signs 4 0x9076608470636052))).map Grid.toRows)
private def box17503_6_gram527_run32 : Option (Grid 11) := box17503_6_gram527_run32Rows.map Grid.ofRows
private theorem box17503_6_gram527_run32_eq : (box17503_6_gram527_run24.bind (run row17503Orientation.signs 4 0x9076608470636052)) = box17503_6_gram527_run32 := by decide +kernel

private theorem box17503_6_gram527_run : box17503_6_gram523_right.bind (run row17503Orientation.signs 36 0x90766084706360528671657163a951986194508475a154a1a671403164a961a995a85198a697619495a397a1938143819081a94153a891a851a864a791a4718387a184a174a1a381) = box17503_6_gram527_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x90766084706360528671657163a951986194508475a154a1a671403164a961a995a85198a697619495a397a1938143819081a94153a891a851a864a791a4718387a184a174a1a381 box17503_6_gram527_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x90766084706360528671657163a951986194508475a154a1a671403164a961a995a85198a697619495a397a1938143819081a94153a891a8 box17503_6_gram527_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x90766084706360528671657163a951986194508475a154a1a671403164a961a995a85198a6976194 box17503_6_gram527_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x90766084706360528671657163a951986194508475a154a1 box17503_6_gram527_run24_eq (box17503_6_gram527_run32_eq))))

def box17503_6_gram527 : Tree 11 := .close 36 0x90766084706360528671657163a951986194508475a154a1a671403164a961a995a85198a697619495a397a1938143819081a94153a891a851a864a791a4718387a184a174a1a381
private theorem box17503_6_gram527_checked : box17503_6_gram527.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram523_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram527_run (by decide +kernel)

def box17503_6_gram523 : Tree 11 := .split 8 0x7483718387a193814381a08190818031 1 10 (108188775249349) box17503_6_gram524 box17503_6_gram527
private theorem box17503_6_gram523_checked : box17503_6_gram523.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram522_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram523_run box17503_6_gram523_left_eq box17503_6_gram523_right_eq box17503_6_gram524_checked box17503_6_gram527_checked

private def box17503_6_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram522_right.bind (run row17503Orientation.signs 2 0x41a88431))).map Grid.toRows)
private def box17503_6_gram528_run0 : Option (Grid 11) := box17503_6_gram528_run0Rows.map Grid.ofRows
private theorem box17503_6_gram528_run0_eq : (box17503_6_gram522_right.bind (run row17503Orientation.signs 2 0x41a88431)) = box17503_6_gram528_run0 := by decide +kernel

private theorem box17503_6_gram528_run : box17503_6_gram522_right.bind (run row17503Orientation.signs 2 0x41a88431) = box17503_6_gram528_run0 :=
  box17503_6_gram528_run0_eq

def box17503_6_gram528 : Tree 11 := .close 2 0x41a88431
private theorem box17503_6_gram528_checked : box17503_6_gram528.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram522_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram528_run (by decide +kernel)

def box17503_6_gram522 : Tree 11 := .split 1 0xa285 1 8 (172583114980650) box17503_6_gram523 box17503_6_gram528
private theorem box17503_6_gram522_checked : box17503_6_gram522.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram520_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram522_run box17503_6_gram522_left_eq box17503_6_gram522_right_eq box17503_6_gram523_checked box17503_6_gram528_checked

def box17503_6_gram520 : Tree 11 := .split 3 0x84a190a1a941 8 10 (-171787356780043) box17503_6_gram521 box17503_6_gram522
private theorem box17503_6_gram520_checked : box17503_6_gram520.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram519_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram520_run box17503_6_gram520_left_eq box17503_6_gram520_right_eq box17503_6_gram521_checked box17503_6_gram522_checked

private def box17503_6_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram519_right.bind (run row17503Orientation.signs 2 0x91a891a4))).map Grid.toRows)
private def box17503_6_gram529_run0 : Option (Grid 11) := box17503_6_gram529_run0Rows.map Grid.ofRows
private theorem box17503_6_gram529_run0_eq : (box17503_6_gram519_right.bind (run row17503Orientation.signs 2 0x91a891a4)) = box17503_6_gram529_run0 := by decide +kernel

private theorem box17503_6_gram529_run : box17503_6_gram519_right.bind (run row17503Orientation.signs 2 0x91a891a4) = box17503_6_gram529_run0 :=
  box17503_6_gram529_run0_eq

def box17503_6_gram529 : Tree 11 := .close 2 0x91a891a4
private theorem box17503_6_gram529_checked : box17503_6_gram529.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram519_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram529_run (by decide +kernel)

def box17503_6_gram519 : Tree 11 := .split 4 0x903191a8a0818431 1 10 (120908491555488) box17503_6_gram520 box17503_6_gram529
private theorem box17503_6_gram519_checked : box17503_6_gram519.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram489_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram519_run box17503_6_gram519_left_eq box17503_6_gram519_right_eq box17503_6_gram520_checked box17503_6_gram529_checked

def box17503_6_gram489 : Tree 11 := .split 3 0x82a5a28582a5 1 8 (147939440568982) box17503_6_gram490 box17503_6_gram519
theorem box17503_6_gram489_checked : box17503_6_gram489.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram488_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram489_run box17503_6_gram489_left_eq box17503_6_gram489_right_eq box17503_6_gram490_checked box17503_6_gram519_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
