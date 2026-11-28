module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

/-! # Gram checks for row 27686 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_3_gram708_run : box27686_3_gram707_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram707_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram707_left

private def box27686_3_gram708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram707_left 0 0 1 7 (-86208089128673) false).map Grid.toRows)
private def box27686_3_gram708_left : Option (Grid 12) := box27686_3_gram708_leftRows.map Grid.ofRows
private theorem box27686_3_gram708_left_eq : splitChild? row27686Orientation.signs box27686_3_gram707_left 0 0 1 7 (-86208089128673) false = box27686_3_gram708_left := by decide +kernel

private def box27686_3_gram708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram707_left 0 0 1 7 (-86208089128673) true).map Grid.toRows)
private def box27686_3_gram708_right : Option (Grid 12) := box27686_3_gram708_rightRows.map Grid.ofRows
private theorem box27686_3_gram708_right_eq : splitChild? row27686Orientation.signs box27686_3_gram707_left 0 0 1 7 (-86208089128673) true = box27686_3_gram708_right := by decide +kernel

private def box27686_3_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram708_left.bind (run row27686Orientation.signs 8 0x9230a974507343713271973175317031))).map Grid.toRows)
private def box27686_3_gram709_run0 : Option (Grid 12) := box27686_3_gram709_run0Rows.map Grid.ofRows
private theorem box27686_3_gram709_run0_eq : (box27686_3_gram708_left.bind (run row27686Orientation.signs 8 0x9230a974507343713271973175317031)) = box27686_3_gram709_run0 := by decide +kernel

private theorem box27686_3_gram709_run : box27686_3_gram708_left.bind (run row27686Orientation.signs 8 0x9230a974507343713271973175317031) = box27686_3_gram709_run0 :=
  box27686_3_gram709_run0_eq

private def box27686_3_gram709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram709_run0 0 0 1 10 (133535555458154) false).map Grid.toRows)
private def box27686_3_gram709_left : Option (Grid 12) := box27686_3_gram709_leftRows.map Grid.ofRows
private theorem box27686_3_gram709_left_eq : splitChild? row27686Orientation.signs box27686_3_gram709_run0 0 0 1 10 (133535555458154) false = box27686_3_gram709_left := by decide +kernel

private def box27686_3_gram709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram709_run0 0 0 1 10 (133535555458154) true).map Grid.toRows)
private def box27686_3_gram709_right : Option (Grid 12) := box27686_3_gram709_rightRows.map Grid.ofRows
private theorem box27686_3_gram709_right_eq : splitChild? row27686Orientation.signs box27686_3_gram709_run0 0 0 1 10 (133535555458154) true = box27686_3_gram709_right := by decide +kernel

private def box27686_3_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram709_left.bind (run row27686Orientation.signs 7 0xa983a341435175a154a1a471a051))).map Grid.toRows)
private def box27686_3_gram710_run0 : Option (Grid 12) := box27686_3_gram710_run0Rows.map Grid.ofRows
private theorem box27686_3_gram710_run0_eq : (box27686_3_gram709_left.bind (run row27686Orientation.signs 7 0xa983a341435175a154a1a471a051)) = box27686_3_gram710_run0 := by decide +kernel

private theorem box27686_3_gram710_run : box27686_3_gram709_left.bind (run row27686Orientation.signs 7 0xa983a341435175a154a1a471a051) = box27686_3_gram710_run0 :=
  box27686_3_gram710_run0_eq

private def box27686_3_gram710_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram710_run0 0 0 3 7 (71240777592911) false).map Grid.toRows)
private def box27686_3_gram710_left : Option (Grid 12) := box27686_3_gram710_leftRows.map Grid.ofRows
private theorem box27686_3_gram710_left_eq : splitChild? row27686Orientation.signs box27686_3_gram710_run0 0 0 3 7 (71240777592911) false = box27686_3_gram710_left := by decide +kernel

private def box27686_3_gram710_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram710_run0 0 0 3 7 (71240777592911) true).map Grid.toRows)
private def box27686_3_gram710_right : Option (Grid 12) := box27686_3_gram710_rightRows.map Grid.ofRows
private theorem box27686_3_gram710_right_eq : splitChild? row27686Orientation.signs box27686_3_gram710_run0 0 0 3 7 (71240777592911) true = box27686_3_gram710_right := by decide +kernel

private def box27686_3_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram710_left.bind (run row27686Orientation.signs 30 0x913090a4a094a084917497a38493a983a34198a0a490a980984080a984a58493a983857380739871a940974087a39173a073a3415431403143717031))).map Grid.toRows)
private def box27686_3_gram711_run0 : Option (Grid 12) := box27686_3_gram711_run0Rows.map Grid.ofRows
private theorem box27686_3_gram711_run0_eq : (box27686_3_gram710_left.bind (run row27686Orientation.signs 30 0x913090a4a094a084917497a38493a983a34198a0a490a980984080a984a58493a983857380739871a940974087a39173a073a3415431403143717031)) = box27686_3_gram711_run0 := by decide +kernel

private theorem box27686_3_gram711_run : box27686_3_gram710_left.bind (run row27686Orientation.signs 30 0x913090a4a094a084917497a38493a983a34198a0a490a980984080a984a58493a983857380739871a940974087a39173a073a3415431403143717031) = box27686_3_gram711_run0 :=
  box27686_3_gram711_run0_eq

def box27686_3_gram711 : Tree 12 := .close 30 0x913090a4a094a084917497a38493a983a34198a0a490a980984080a984a58493a983857380739871a940974087a39173a073a3415431403143717031
private theorem box27686_3_gram711_checked : box27686_3_gram711.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram710_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram711_run (by decide +kernel)

private def box27686_3_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram710_right.bind (run row27686Orientation.signs 14 0xa094a98398a0a940984084a7a3758493a07380734371873175317031))).map Grid.toRows)
private def box27686_3_gram712_run0 : Option (Grid 12) := box27686_3_gram712_run0Rows.map Grid.ofRows
private theorem box27686_3_gram712_run0_eq : (box27686_3_gram710_right.bind (run row27686Orientation.signs 14 0xa094a98398a0a940984084a7a3758493a07380734371873175317031)) = box27686_3_gram712_run0 := by decide +kernel

private theorem box27686_3_gram712_run : box27686_3_gram710_right.bind (run row27686Orientation.signs 14 0xa094a98398a0a940984084a7a3758493a07380734371873175317031) = box27686_3_gram712_run0 :=
  box27686_3_gram712_run0_eq

def box27686_3_gram712 : Tree 12 := .close 14 0xa094a98398a0a940984084a7a3758493a07380734371873175317031
private theorem box27686_3_gram712_checked : box27686_3_gram712.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram710_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram712_run (by decide +kernel)

def box27686_3_gram710 : Tree 12 := .split 7 0xa983a341435175a154a1a471a051 3 7 (71240777592911) box27686_3_gram711 box27686_3_gram712
private theorem box27686_3_gram710_checked : box27686_3_gram710.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram709_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram710_run box27686_3_gram710_left_eq box27686_3_gram710_right_eq box27686_3_gram711_checked box27686_3_gram712_checked

private def box27686_3_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram709_right.bind (run row27686Orientation.signs 32 0xa273403132a043a7a27332a0a490a27332a0a983a273a073a341403198a03270a940984087a380a38493a983a0734351a051a341403184a7a37587a35471537143517051a341a3754375507375a154a1a471))).map Grid.toRows)
private def box27686_3_gram713_run0 : Option (Grid 12) := box27686_3_gram713_run0Rows.map Grid.ofRows
private theorem box27686_3_gram713_run0_eq : (box27686_3_gram709_right.bind (run row27686Orientation.signs 32 0xa273403132a043a7a27332a0a490a27332a0a983a273a073a341403198a03270a940984087a380a38493a983a0734351a051a341403184a7a37587a35471537143517051a341a3754375507375a154a1a471)) = box27686_3_gram713_run0 := by decide +kernel

private def box27686_3_gram713_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram713_run0.bind (run row27686Orientation.signs 9 0xa273403132a043a7a27332a0a490a27332a0))).map Grid.toRows)
private def box27686_3_gram713_run32 : Option (Grid 12) := box27686_3_gram713_run32Rows.map Grid.ofRows
private theorem box27686_3_gram713_run32_eq : (box27686_3_gram713_run0.bind (run row27686Orientation.signs 9 0xa273403132a043a7a27332a0a490a27332a0)) = box27686_3_gram713_run32 := by decide +kernel

private theorem box27686_3_gram713_run : box27686_3_gram709_right.bind (run row27686Orientation.signs 41 0xa273403132a043a7a27332a0a490a27332a0a983a273a073a341403198a03270a940984087a380a38493a983a0734351a051a341403184a7a37587a35471537143517051a341a3754375507375a154a1a471) = box27686_3_gram713_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xa273403132a043a7a27332a0a490a27332a0a983a273a073a341403198a03270a940984087a380a38493a983a0734351a051a341403184a7a37587a35471537143517051a341a3754375507375a154a1a471 box27686_3_gram713_run0_eq (box27686_3_gram713_run32_eq)

private def box27686_3_gram713_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram713_run32 0 0 3 7 (71240777592911) false).map Grid.toRows)
private def box27686_3_gram713_left : Option (Grid 12) := box27686_3_gram713_leftRows.map Grid.ofRows
private theorem box27686_3_gram713_left_eq : splitChild? row27686Orientation.signs box27686_3_gram713_run32 0 0 3 7 (71240777592911) false = box27686_3_gram713_left := by decide +kernel

private def box27686_3_gram713_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram713_run32 0 0 3 7 (71240777592911) true).map Grid.toRows)
private def box27686_3_gram713_right : Option (Grid 12) := box27686_3_gram713_rightRows.map Grid.ofRows
private theorem box27686_3_gram713_right_eq : splitChild? row27686Orientation.signs box27686_3_gram713_run32 0 0 3 7 (71240777592911) true = box27686_3_gram713_right := by decide +kernel

private def box27686_3_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram713_left.bind (run row27686Orientation.signs 32 0xb065b094b573b753b453b5626052b781b481b28154715371874190315031403184a082a0849080a9b398b19843a782a752b6a375b265b184917498a375a3b2a390a3b793b1938193a9839783b573a2735273917321738073b79253718741a341403184a092a032a0a4908490a9409840974080a9b39884a743a7a375917498a387a375a3b2a390a3b79387938193a9839783b083a2739173a073807353717051a341403132a0a490a94098409740b3a9b39884a743a7a375917497a387a375a390a387938493a983a273a073a3415031403198a032a0a490a940974043a7a375a273a07380735371703132a0))).map Grid.toRows)
private def box27686_3_gram714_run0 : Option (Grid 12) := box27686_3_gram714_run0Rows.map Grid.ofRows
private theorem box27686_3_gram714_run0_eq : (box27686_3_gram713_left.bind (run row27686Orientation.signs 32 0xb065b094b573b753b453b5626052b781b481b28154715371874190315031403184a082a0849080a9b398b19843a782a752b6a375b265b184917498a375a3b2a390a3b793b1938193a9839783b573a2735273917321738073b79253718741a341403184a092a032a0a4908490a9409840974080a9b39884a743a7a375917498a387a375a3b2a390a3b79387938193a9839783b083a2739173a073807353717051a341403132a0a490a94098409740b3a9b39884a743a7a375917497a387a375a390a387938493a983a273a073a3415031403198a032a0a490a940974043a7a375a273a07380735371703132a0)) = box27686_3_gram714_run0 := by decide +kernel

private def box27686_3_gram714_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram714_run0.bind (run row27686Orientation.signs 32 0xb065b094b573b753b453b5626052b781b481b28154715371874190315031403184a082a0849080a9b398b19843a782a752b6a375b265b184917498a375a3b2a390a3b793b1938193a9839783b573a2735273917321738073b79253718741a341403184a092a032a0a4908490a9409840974080a9b39884a743a7a375917498a387a375a3b2a390a3b79387938193a9839783b083a2739173a073807353717051a341403132a0a490a9409840))).map Grid.toRows)
private def box27686_3_gram714_run32 : Option (Grid 12) := box27686_3_gram714_run32Rows.map Grid.ofRows
private theorem box27686_3_gram714_run32_eq : (box27686_3_gram714_run0.bind (run row27686Orientation.signs 32 0xb065b094b573b753b453b5626052b781b481b28154715371874190315031403184a082a0849080a9b398b19843a782a752b6a375b265b184917498a375a3b2a390a3b793b1938193a9839783b573a2735273917321738073b79253718741a341403184a092a032a0a4908490a9409840974080a9b39884a743a7a375917498a387a375a3b2a390a3b79387938193a9839783b083a2739173a073807353717051a341403132a0a490a9409840)) = box27686_3_gram714_run32 := by decide +kernel

private def box27686_3_gram714_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram714_run32.bind (run row27686Orientation.signs 32 0xb065b094b573b753b453b5626052b781b481b28154715371874190315031403184a082a0849080a9b398b19843a782a752b6a375b265b184917498a375a3b2a390a3b793b1938193a9839783b573a2735273917321738073b79253718741a341403184a092a032a0a4908490))).map Grid.toRows)
private def box27686_3_gram714_run64 : Option (Grid 12) := box27686_3_gram714_run64Rows.map Grid.ofRows
private theorem box27686_3_gram714_run64_eq : (box27686_3_gram714_run32.bind (run row27686Orientation.signs 32 0xb065b094b573b753b453b5626052b781b481b28154715371874190315031403184a082a0849080a9b398b19843a782a752b6a375b265b184917498a375a3b2a390a3b793b1938193a9839783b573a2735273917321738073b79253718741a341403184a092a032a0a4908490)) = box27686_3_gram714_run64 := by decide +kernel

private def box27686_3_gram714_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram714_run64.bind (run row27686Orientation.signs 22 0xb065b094b573b753b453b5626052b781b481b28154715371874190315031403184a082a0849080a9b398b198))).map Grid.toRows)
private def box27686_3_gram714_run96 : Option (Grid 12) := box27686_3_gram714_run96Rows.map Grid.ofRows
private theorem box27686_3_gram714_run96_eq : (box27686_3_gram714_run64.bind (run row27686Orientation.signs 22 0xb065b094b573b753b453b5626052b781b481b28154715371874190315031403184a082a0849080a9b398b198)) = box27686_3_gram714_run96 := by decide +kernel

private theorem box27686_3_gram714_run : box27686_3_gram713_left.bind (run row27686Orientation.signs 118 0xb065b094b573b753b453b5626052b781b481b28154715371874190315031403184a082a0849080a9b398b19843a782a752b6a375b265b184917498a375a3b2a390a3b793b1938193a9839783b573a2735273917321738073b79253718741a341403184a092a032a0a4908490a9409840974080a9b39884a743a7a375917498a387a375a3b2a390a3b79387938193a9839783b083a2739173a073807353717051a341403132a0a490a94098409740b3a9b39884a743a7a375917497a387a375a390a387938493a983a273a073a3415031403198a032a0a490a940974043a7a375a273a07380735371703132a0) = box27686_3_gram714_run96 :=
  run_from_eq row27686Orientation.signs 32 86 0xb065b094b573b753b453b5626052b781b481b28154715371874190315031403184a082a0849080a9b398b19843a782a752b6a375b265b184917498a375a3b2a390a3b793b1938193a9839783b573a2735273917321738073b79253718741a341403184a092a032a0a4908490a9409840974080a9b39884a743a7a375917498a387a375a3b2a390a3b79387938193a9839783b083a2739173a073807353717051a341403132a0a490a94098409740b3a9b39884a743a7a375917497a387a375a390a387938493a983a273a073a3415031403198a032a0a490a940974043a7a375a273a07380735371703132a0 box27686_3_gram714_run0_eq (run_from_eq row27686Orientation.signs 32 54 0xb065b094b573b753b453b5626052b781b481b28154715371874190315031403184a082a0849080a9b398b19843a782a752b6a375b265b184917498a375a3b2a390a3b793b1938193a9839783b573a2735273917321738073b79253718741a341403184a092a032a0a4908490a9409840974080a9b39884a743a7a375917498a387a375a3b2a390a3b79387938193a9839783b083a2739173a073807353717051a341403132a0a490a9409840 box27686_3_gram714_run32_eq (run_from_eq row27686Orientation.signs 32 22 0xb065b094b573b753b453b5626052b781b481b28154715371874190315031403184a082a0849080a9b398b19843a782a752b6a375b265b184917498a375a3b2a390a3b793b1938193a9839783b573a2735273917321738073b79253718741a341403184a092a032a0a4908490 box27686_3_gram714_run64_eq (box27686_3_gram714_run96_eq)))

def box27686_3_gram714 : Tree 12 := .close 118 0xb065b094b573b753b453b5626052b781b481b28154715371874190315031403184a082a0849080a9b398b19843a782a752b6a375b265b184917498a375a3b2a390a3b793b1938193a9839783b573a2735273917321738073b79253718741a341403184a092a032a0a4908490a9409840974080a9b39884a743a7a375917498a387a375a3b2a390a3b79387938193a9839783b083a2739173a073807353717051a341403132a0a490a94098409740b3a9b39884a743a7a375917497a387a375a390a387938493a983a273a073a3415031403198a032a0a490a940974043a7a375a273a07380735371703132a0
private theorem box27686_3_gram714_checked : box27686_3_gram714.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram713_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram714_run (by decide +kernel)

private def box27686_3_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram713_right.bind (run row27686Orientation.signs 6 0x31a773a571a5a37553717531))).map Grid.toRows)
private def box27686_3_gram715_run0 : Option (Grid 12) := box27686_3_gram715_run0Rows.map Grid.ofRows
private theorem box27686_3_gram715_run0_eq : (box27686_3_gram713_right.bind (run row27686Orientation.signs 6 0x31a773a571a5a37553717531)) = box27686_3_gram715_run0 := by decide +kernel

private theorem box27686_3_gram715_run : box27686_3_gram713_right.bind (run row27686Orientation.signs 6 0x31a773a571a5a37553717531) = box27686_3_gram715_run0 :=
  box27686_3_gram715_run0_eq

def box27686_3_gram715 : Tree 12 := .close 6 0x31a773a571a5a37553717531
private theorem box27686_3_gram715_checked : box27686_3_gram715.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram713_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram715_run (by decide +kernel)

def box27686_3_gram713 : Tree 12 := .split 41 0xa273403132a043a7a27332a0a490a27332a0a983a273a073a341403198a03270a940984087a380a38493a983a0734351a051a341403184a7a37587a35471537143517051a341a3754375507375a154a1a471 3 7 (71240777592911) box27686_3_gram714 box27686_3_gram715
private theorem box27686_3_gram713_checked : box27686_3_gram713.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram709_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram713_run box27686_3_gram713_left_eq box27686_3_gram713_right_eq box27686_3_gram714_checked box27686_3_gram715_checked

def box27686_3_gram709 : Tree 12 := .split 8 0x9230a974507343713271973175317031 1 10 (133535555458154) box27686_3_gram710 box27686_3_gram713
private theorem box27686_3_gram709_checked : box27686_3_gram709.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram708_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram709_run box27686_3_gram709_left_eq box27686_3_gram709_right_eq box27686_3_gram710_checked box27686_3_gram713_checked

private def box27686_3_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram708_right.bind (run row27686Orientation.signs 6 0x4351a9419541a47154717031))).map Grid.toRows)
private def box27686_3_gram716_run0 : Option (Grid 12) := box27686_3_gram716_run0Rows.map Grid.ofRows
private theorem box27686_3_gram716_run0_eq : (box27686_3_gram708_right.bind (run row27686Orientation.signs 6 0x4351a9419541a47154717031)) = box27686_3_gram716_run0 := by decide +kernel

private theorem box27686_3_gram716_run : box27686_3_gram708_right.bind (run row27686Orientation.signs 6 0x4351a9419541a47154717031) = box27686_3_gram716_run0 :=
  box27686_3_gram716_run0_eq

private def box27686_3_gram716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram716_run0 0 0 1 10 (133535555458154) false).map Grid.toRows)
private def box27686_3_gram716_left : Option (Grid 12) := box27686_3_gram716_leftRows.map Grid.ofRows
private theorem box27686_3_gram716_left_eq : splitChild? row27686Orientation.signs box27686_3_gram716_run0 0 0 1 10 (133535555458154) false = box27686_3_gram716_left := by decide +kernel

private def box27686_3_gram716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram716_run0 0 0 1 10 (133535555458154) true).map Grid.toRows)
private def box27686_3_gram716_right : Option (Grid 12) := box27686_3_gram716_rightRows.map Grid.ofRows
private theorem box27686_3_gram716_right_eq : splitChild? row27686Orientation.signs box27686_3_gram716_run0 0 0 1 10 (133535555458154) true = box27686_3_gram716_right := by decide +kernel

private def box27686_3_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram716_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471))).map Grid.toRows)
private def box27686_3_gram717_run0 : Option (Grid 12) := box27686_3_gram717_run0Rows.map Grid.ofRows
private theorem box27686_3_gram717_run0_eq : (box27686_3_gram716_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471)) = box27686_3_gram717_run0 := by decide +kernel

private theorem box27686_3_gram717_run : box27686_3_gram716_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471) = box27686_3_gram717_run0 :=
  box27686_3_gram717_run0_eq

private def box27686_3_gram717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram717_run0 0 0 3 7 (71240777592911) false).map Grid.toRows)
private def box27686_3_gram717_left : Option (Grid 12) := box27686_3_gram717_leftRows.map Grid.ofRows
private theorem box27686_3_gram717_left_eq : splitChild? row27686Orientation.signs box27686_3_gram717_run0 0 0 3 7 (71240777592911) false = box27686_3_gram717_left := by decide +kernel

private def box27686_3_gram717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram717_run0 0 0 3 7 (71240777592911) true).map Grid.toRows)
private def box27686_3_gram717_right : Option (Grid 12) := box27686_3_gram717_rightRows.map Grid.ofRows
private theorem box27686_3_gram717_right_eq : splitChild? row27686Orientation.signs box27686_3_gram717_run0 0 0 3 7 (71240777592911) true = box27686_3_gram717_right := by decide +kernel

private def box27686_3_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram717_left.bind (run row27686Orientation.signs 16 0xa490a98398a0a9839840849384308073a94087a3a073a3414031a37143717031))).map Grid.toRows)
private def box27686_3_gram718_run0 : Option (Grid 12) := box27686_3_gram718_run0Rows.map Grid.ofRows
private theorem box27686_3_gram718_run0_eq : (box27686_3_gram717_left.bind (run row27686Orientation.signs 16 0xa490a98398a0a9839840849384308073a94087a3a073a3414031a37143717031)) = box27686_3_gram718_run0 := by decide +kernel

private theorem box27686_3_gram718_run : box27686_3_gram717_left.bind (run row27686Orientation.signs 16 0xa490a98398a0a9839840849384308073a94087a3a073a3414031a37143717031) = box27686_3_gram718_run0 :=
  box27686_3_gram718_run0_eq

private def box27686_3_gram718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram718_run0 0 0 1 7 (-74376222546302) false).map Grid.toRows)
private def box27686_3_gram718_left : Option (Grid 12) := box27686_3_gram718_leftRows.map Grid.ofRows
private theorem box27686_3_gram718_left_eq : splitChild? row27686Orientation.signs box27686_3_gram718_run0 0 0 1 7 (-74376222546302) false = box27686_3_gram718_left := by decide +kernel

private def box27686_3_gram718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram718_run0 0 0 1 7 (-74376222546302) true).map Grid.toRows)
private def box27686_3_gram718_right : Option (Grid 12) := box27686_3_gram718_rightRows.map Grid.ofRows
private theorem box27686_3_gram718_right_eq : splitChild? row27686Orientation.signs box27686_3_gram718_run0 0 0 1 7 (-74376222546302) true = box27686_3_gram718_right := by decide +kernel

private def box27686_3_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram718_left.bind (run row27686Orientation.signs 20 0xa0848493a0838073984387a18471a341403184a0a49080a487a38493a983a073a471a37143717031))).map Grid.toRows)
private def box27686_3_gram719_run0 : Option (Grid 12) := box27686_3_gram719_run0Rows.map Grid.ofRows
private theorem box27686_3_gram719_run0_eq : (box27686_3_gram718_left.bind (run row27686Orientation.signs 20 0xa0848493a0838073984387a18471a341403184a0a49080a487a38493a983a073a471a37143717031)) = box27686_3_gram719_run0 := by decide +kernel

private theorem box27686_3_gram719_run : box27686_3_gram718_left.bind (run row27686Orientation.signs 20 0xa0848493a0838073984387a18471a341403184a0a49080a487a38493a983a073a471a37143717031) = box27686_3_gram719_run0 :=
  box27686_3_gram719_run0_eq

def box27686_3_gram719 : Tree 12 := .close 20 0xa0848493a0838073984387a18471a341403184a0a49080a487a38493a983a073a471a37143717031
private theorem box27686_3_gram719_checked : box27686_3_gram719.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram718_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram719_run (by decide +kernel)

private def box27686_3_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram718_right.bind (run row27686Orientation.signs 32 0x91a8917498a38193978387a1a34198a091a0a490a940a084917484938193a9839783a0738073984384718741a341403184a087a3849380739143a471a37143717031))).map Grid.toRows)
private def box27686_3_gram720_run0 : Option (Grid 12) := box27686_3_gram720_run0Rows.map Grid.ofRows
private theorem box27686_3_gram720_run0_eq : (box27686_3_gram718_right.bind (run row27686Orientation.signs 32 0x91a8917498a38193978387a1a34198a091a0a490a940a084917484938193a9839783a0738073984384718741a341403184a087a3849380739143a471a37143717031)) = box27686_3_gram720_run0 := by decide +kernel

private def box27686_3_gram720_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram720_run0.bind (run row27686Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box27686_3_gram720_run32 : Option (Grid 12) := box27686_3_gram720_run32Rows.map Grid.ofRows
private theorem box27686_3_gram720_run32_eq : (box27686_3_gram720_run0.bind (run row27686Orientation.signs 1 0x91a8)) = box27686_3_gram720_run32 := by decide +kernel

private theorem box27686_3_gram720_run : box27686_3_gram718_right.bind (run row27686Orientation.signs 33 0x91a8917498a38193978387a1a34198a091a0a490a940a084917484938193a9839783a0738073984384718741a341403184a087a3849380739143a471a37143717031) = box27686_3_gram720_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x91a8917498a38193978387a1a34198a091a0a490a940a084917484938193a9839783a0738073984384718741a341403184a087a3849380739143a471a37143717031 box27686_3_gram720_run0_eq (box27686_3_gram720_run32_eq)

def box27686_3_gram720 : Tree 12 := .close 33 0x91a8917498a38193978387a1a34198a091a0a490a940a084917484938193a9839783a0738073984384718741a341403184a087a3849380739143a471a37143717031
private theorem box27686_3_gram720_checked : box27686_3_gram720.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram718_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram720_run (by decide +kernel)

def box27686_3_gram718 : Tree 12 := .split 16 0xa490a98398a0a9839840849384308073a94087a3a073a3414031a37143717031 1 7 (-74376222546302) box27686_3_gram719 box27686_3_gram720
private theorem box27686_3_gram718_checked : box27686_3_gram718.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram717_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram718_run box27686_3_gram718_left_eq box27686_3_gram718_right_eq box27686_3_gram719_checked box27686_3_gram720_checked

private def box27686_3_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram717_right.bind (run row27686Orientation.signs 3 0x403185734371))).map Grid.toRows)
private def box27686_3_gram721_run0 : Option (Grid 12) := box27686_3_gram721_run0Rows.map Grid.ofRows
private theorem box27686_3_gram721_run0_eq : (box27686_3_gram717_right.bind (run row27686Orientation.signs 3 0x403185734371)) = box27686_3_gram721_run0 := by decide +kernel

private theorem box27686_3_gram721_run : box27686_3_gram717_right.bind (run row27686Orientation.signs 3 0x403185734371) = box27686_3_gram721_run0 :=
  box27686_3_gram721_run0_eq

private def box27686_3_gram721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram721_run0 0 0 1 7 (-74376222546302) false).map Grid.toRows)
private def box27686_3_gram721_left : Option (Grid 12) := box27686_3_gram721_leftRows.map Grid.ofRows
private theorem box27686_3_gram721_left_eq : splitChild? row27686Orientation.signs box27686_3_gram721_run0 0 0 1 7 (-74376222546302) false = box27686_3_gram721_left := by decide +kernel

private def box27686_3_gram721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram721_run0 0 0 1 7 (-74376222546302) true).map Grid.toRows)
private def box27686_3_gram721_right : Option (Grid 12) := box27686_3_gram721_rightRows.map Grid.ofRows
private theorem box27686_3_gram721_right_eq : splitChild? row27686Orientation.signs box27686_3_gram721_run0 0 0 1 7 (-74376222546302) true = box27686_3_gram721_right := by decide +kernel

private def box27686_3_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram721_left.bind (run row27686Orientation.signs 17 0xa0848493807387a198a084a0a940984084a787a380a38493a073a471a37143717031))).map Grid.toRows)
private def box27686_3_gram722_run0 : Option (Grid 12) := box27686_3_gram722_run0Rows.map Grid.ofRows
private theorem box27686_3_gram722_run0_eq : (box27686_3_gram721_left.bind (run row27686Orientation.signs 17 0xa0848493807387a198a084a0a940984084a787a380a38493a073a471a37143717031)) = box27686_3_gram722_run0 := by decide +kernel

private theorem box27686_3_gram722_run : box27686_3_gram721_left.bind (run row27686Orientation.signs 17 0xa0848493807387a198a084a0a940984084a787a380a38493a073a471a37143717031) = box27686_3_gram722_run0 :=
  box27686_3_gram722_run0_eq

def box27686_3_gram722 : Tree 12 := .close 17 0xa0848493807387a198a084a0a940984084a787a380a38493a073a471a37143717031
private theorem box27686_3_gram722_checked : box27686_3_gram722.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram721_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram722_run (by decide +kernel)

private def box27686_3_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram721_right.bind (run row27686Orientation.signs 32 0x81a787a471948193978387a1874198a084a091a0a490a98080a4a08491748493819397838073984387a1847198a084a08490a940984084a787a380a38493a07398539543914387a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_3_gram723_run0 : Option (Grid 12) := box27686_3_gram723_run0Rows.map Grid.ofRows
private theorem box27686_3_gram723_run0_eq : (box27686_3_gram721_right.bind (run row27686Orientation.signs 32 0x81a787a471948193978387a1874198a084a091a0a490a98080a4a08491748493819397838073984387a1847198a084a08490a940984084a787a380a38493a07398539543914387a1a4715471a371537143717031)) = box27686_3_gram723_run0 := by decide +kernel

private def box27686_3_gram723_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram723_run0.bind (run row27686Orientation.signs 10 0x81a787a471948193978387a1874198a084a091a0))).map Grid.toRows)
private def box27686_3_gram723_run32 : Option (Grid 12) := box27686_3_gram723_run32Rows.map Grid.ofRows
private theorem box27686_3_gram723_run32_eq : (box27686_3_gram723_run0.bind (run row27686Orientation.signs 10 0x81a787a471948193978387a1874198a084a091a0)) = box27686_3_gram723_run32 := by decide +kernel

private theorem box27686_3_gram723_run : box27686_3_gram721_right.bind (run row27686Orientation.signs 42 0x81a787a471948193978387a1874198a084a091a0a490a98080a4a08491748493819397838073984387a1847198a084a08490a940984084a787a380a38493a07398539543914387a1a4715471a371537143717031) = box27686_3_gram723_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x81a787a471948193978387a1874198a084a091a0a490a98080a4a08491748493819397838073984387a1847198a084a08490a940984084a787a380a38493a07398539543914387a1a4715471a371537143717031 box27686_3_gram723_run0_eq (box27686_3_gram723_run32_eq)

def box27686_3_gram723 : Tree 12 := .close 42 0x81a787a471948193978387a1874198a084a091a0a490a98080a4a08491748493819397838073984387a1847198a084a08490a940984084a787a380a38493a07398539543914387a1a4715471a371537143717031
private theorem box27686_3_gram723_checked : box27686_3_gram723.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram721_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram723_run (by decide +kernel)

def box27686_3_gram721 : Tree 12 := .split 3 0x403185734371 1 7 (-74376222546302) box27686_3_gram722 box27686_3_gram723
private theorem box27686_3_gram721_checked : box27686_3_gram721.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram717_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram721_run box27686_3_gram721_left_eq box27686_3_gram721_right_eq box27686_3_gram722_checked box27686_3_gram723_checked

def box27686_3_gram717 : Tree 12 := .split 4 0xa051507375a1a471 3 7 (71240777592911) box27686_3_gram718 box27686_3_gram721
private theorem box27686_3_gram717_checked : box27686_3_gram717.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram716_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram717_run box27686_3_gram717_left_eq box27686_3_gram717_right_eq box27686_3_gram718_checked box27686_3_gram721_checked

private def box27686_3_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram716_right.bind (run row27686Orientation.signs 2 0x923075a1))).map Grid.toRows)
private def box27686_3_gram724_run0 : Option (Grid 12) := box27686_3_gram724_run0Rows.map Grid.ofRows
private theorem box27686_3_gram724_run0_eq : (box27686_3_gram716_right.bind (run row27686Orientation.signs 2 0x923075a1)) = box27686_3_gram724_run0 := by decide +kernel

private theorem box27686_3_gram724_run : box27686_3_gram716_right.bind (run row27686Orientation.signs 2 0x923075a1) = box27686_3_gram724_run0 :=
  box27686_3_gram724_run0_eq

private def box27686_3_gram724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram724_run0 0 0 3 7 (71240777592911) false).map Grid.toRows)
private def box27686_3_gram724_left : Option (Grid 12) := box27686_3_gram724_leftRows.map Grid.ofRows
private theorem box27686_3_gram724_left_eq : splitChild? row27686Orientation.signs box27686_3_gram724_run0 0 0 3 7 (71240777592911) false = box27686_3_gram724_left := by decide +kernel

private def box27686_3_gram724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram724_run0 0 0 3 7 (71240777592911) true).map Grid.toRows)
private def box27686_3_gram724_right : Option (Grid 12) := box27686_3_gram724_rightRows.map Grid.ofRows
private theorem box27686_3_gram724_right_eq : splitChild? row27686Orientation.signs box27686_3_gram724_run0 0 0 3 7 (71240777592911) true = box27686_3_gram724_right := by decide +kernel

private theorem box27686_3_gram725_run : box27686_3_gram724_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram724_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram724_left

private def box27686_3_gram725_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram724_left 0 0 1 7 (-74376222546302) false).map Grid.toRows)
private def box27686_3_gram725_left : Option (Grid 12) := box27686_3_gram725_leftRows.map Grid.ofRows
private theorem box27686_3_gram725_left_eq : splitChild? row27686Orientation.signs box27686_3_gram724_left 0 0 1 7 (-74376222546302) false = box27686_3_gram725_left := by decide +kernel

private def box27686_3_gram725_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram724_left 0 0 1 7 (-74376222546302) true).map Grid.toRows)
private def box27686_3_gram725_right : Option (Grid 12) := box27686_3_gram725_rightRows.map Grid.ofRows
private theorem box27686_3_gram725_right_eq : splitChild? row27686Orientation.signs box27686_3_gram724_left 0 0 1 7 (-74376222546302) true = box27686_3_gram725_right := by decide +kernel

private def box27686_3_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram725_left.bind (run row27686Orientation.signs 29 0x984084a787938493819398738073a94098409740914084a787a380a38493a051a341503140315073985395439143a47154715371437197317031))).map Grid.toRows)
private def box27686_3_gram726_run0 : Option (Grid 12) := box27686_3_gram726_run0Rows.map Grid.ofRows
private theorem box27686_3_gram726_run0_eq : (box27686_3_gram725_left.bind (run row27686Orientation.signs 29 0x984084a787938493819398738073a94098409740914084a787a380a38493a051a341503140315073985395439143a47154715371437197317031)) = box27686_3_gram726_run0 := by decide +kernel

private theorem box27686_3_gram726_run : box27686_3_gram725_left.bind (run row27686Orientation.signs 29 0x984084a787938493819398738073a94098409740914084a787a380a38493a051a341503140315073985395439143a47154715371437197317031) = box27686_3_gram726_run0 :=
  box27686_3_gram726_run0_eq

private def box27686_3_gram726_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram726_run0 0 0 1 10 (145367422040525) false).map Grid.toRows)
private def box27686_3_gram726_left : Option (Grid 12) := box27686_3_gram726_leftRows.map Grid.ofRows
private theorem box27686_3_gram726_left_eq : splitChild? row27686Orientation.signs box27686_3_gram726_run0 0 0 1 10 (145367422040525) false = box27686_3_gram726_left := by decide +kernel

private def box27686_3_gram726_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram726_run0 0 0 1 10 (145367422040525) true).map Grid.toRows)
private def box27686_3_gram726_right : Option (Grid 12) := box27686_3_gram726_rightRows.map Grid.ofRows
private theorem box27686_3_gram726_right_eq : splitChild? row27686Orientation.signs box27686_3_gram726_run0 0 0 1 10 (145367422040525) true = box27686_3_gram726_right := by decide +kernel

private def box27686_3_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram726_left.bind (run row27686Orientation.signs 8 0xa194a9749174a983978387a1a471a341))).map Grid.toRows)
private def box27686_3_gram727_run0 : Option (Grid 12) := box27686_3_gram727_run0Rows.map Grid.ofRows
private theorem box27686_3_gram727_run0_eq : (box27686_3_gram726_left.bind (run row27686Orientation.signs 8 0xa194a9749174a983978387a1a471a341)) = box27686_3_gram727_run0 := by decide +kernel

private theorem box27686_3_gram727_run : box27686_3_gram726_left.bind (run row27686Orientation.signs 8 0xa194a9749174a983978387a1a471a341) = box27686_3_gram727_run0 :=
  box27686_3_gram727_run0_eq

def box27686_3_gram727 : Tree 12 := .close 8 0xa194a9749174a983978387a1a471a341
private theorem box27686_3_gram727_checked : box27686_3_gram727.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram726_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram727_run (by decide +kernel)

private def box27686_3_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram726_right.bind (run row27686Orientation.signs 17 0x52b6b2a3b573a2735273b79292a032a0b398b79498a390a3a983a27375a1a051a341))).map Grid.toRows)
private def box27686_3_gram728_run0 : Option (Grid 12) := box27686_3_gram728_run0Rows.map Grid.ofRows
private theorem box27686_3_gram728_run0_eq : (box27686_3_gram726_right.bind (run row27686Orientation.signs 17 0x52b6b2a3b573a2735273b79292a032a0b398b79498a390a3a983a27375a1a051a341)) = box27686_3_gram728_run0 := by decide +kernel

private theorem box27686_3_gram728_run : box27686_3_gram726_right.bind (run row27686Orientation.signs 17 0x52b6b2a3b573a2735273b79292a032a0b398b79498a390a3a983a27375a1a051a341) = box27686_3_gram728_run0 :=
  box27686_3_gram728_run0_eq

def box27686_3_gram728 : Tree 12 := .close 17 0x52b6b2a3b573a2735273b79292a032a0b398b79498a390a3a983a27375a1a051a341
private theorem box27686_3_gram728_checked : box27686_3_gram728.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram726_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram728_run (by decide +kernel)

def box27686_3_gram726 : Tree 12 := .split 29 0x984084a787938493819398738073a94098409740914084a787a380a38493a051a341503140315073985395439143a47154715371437197317031 1 10 (145367422040525) box27686_3_gram727 box27686_3_gram728
private theorem box27686_3_gram726_checked : box27686_3_gram726.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram725_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram726_run box27686_3_gram726_left_eq box27686_3_gram726_right_eq box27686_3_gram727_checked box27686_3_gram728_checked

private def box27686_3_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram725_right.bind (run row27686Orientation.signs 16 0x849398402173a073807363724031327084a787a35073a471a371537143717031))).map Grid.toRows)
private def box27686_3_gram729_run0 : Option (Grid 12) := box27686_3_gram729_run0Rows.map Grid.ofRows
private theorem box27686_3_gram729_run0_eq : (box27686_3_gram725_right.bind (run row27686Orientation.signs 16 0x849398402173a073807363724031327084a787a35073a471a371537143717031)) = box27686_3_gram729_run0 := by decide +kernel

private theorem box27686_3_gram729_run : box27686_3_gram725_right.bind (run row27686Orientation.signs 16 0x849398402173a073807363724031327084a787a35073a471a371537143717031) = box27686_3_gram729_run0 :=
  box27686_3_gram729_run0_eq

private def box27686_3_gram729_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram729_run0 0 0 1 10 (145367422040525) false).map Grid.toRows)
private def box27686_3_gram729_left : Option (Grid 12) := box27686_3_gram729_leftRows.map Grid.ofRows
private theorem box27686_3_gram729_left_eq : splitChild? row27686Orientation.signs box27686_3_gram729_run0 0 0 1 10 (145367422040525) false = box27686_3_gram729_left := by decide +kernel

private def box27686_3_gram729_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram729_run0 0 0 1 10 (145367422040525) true).map Grid.toRows)
private def box27686_3_gram729_right : Option (Grid 12) := box27686_3_gram729_rightRows.map Grid.ofRows
private theorem box27686_3_gram729_right_eq : splitChild? row27686Orientation.signs box27686_3_gram729_run0 0 0 1 10 (145367422040525) true = box27686_3_gram729_right := by decide +kernel

private def box27686_3_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram729_left.bind (run row27686Orientation.signs 24 0x52b6b2a3b573b7929740b398b79498a392a3a9839783a34192a0a940984084a787a380a3a2735273a471a371a051a341))).map Grid.toRows)
private def box27686_3_gram730_run0 : Option (Grid 12) := box27686_3_gram730_run0Rows.map Grid.ofRows
private theorem box27686_3_gram730_run0_eq : (box27686_3_gram729_left.bind (run row27686Orientation.signs 24 0x52b6b2a3b573b7929740b398b79498a392a3a9839783a34192a0a940984084a787a380a3a2735273a471a371a051a341)) = box27686_3_gram730_run0 := by decide +kernel

private theorem box27686_3_gram730_run : box27686_3_gram729_left.bind (run row27686Orientation.signs 24 0x52b6b2a3b573b7929740b398b79498a392a3a9839783a34192a0a940984084a787a380a3a2735273a471a371a051a341) = box27686_3_gram730_run0 :=
  box27686_3_gram730_run0_eq

def box27686_3_gram730 : Tree 12 := .close 24 0x52b6b2a3b573b7929740b398b79498a392a3a9839783a34192a0a940984084a787a380a3a2735273a471a371a051a341
private theorem box27686_3_gram730_checked : box27686_3_gram730.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram729_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram730_run (by decide +kernel)

private def box27686_3_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram729_right.bind (run row27686Orientation.signs 32 0x98b696759783987396719571862176219740914021a761a597a387a382a390a38193a983a273827321737653914363525371a3414031a62132a0a940984084a743a721a761a5a67587a3a2735273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_3_gram731_run0 : Option (Grid 12) := box27686_3_gram731_run0Rows.map Grid.ofRows
private theorem box27686_3_gram731_run0_eq : (box27686_3_gram729_right.bind (run row27686Orientation.signs 32 0x98b696759783987396719571862176219740914021a761a597a387a382a390a38193a983a273827321737653914363525371a3414031a62132a0a940984084a743a721a761a5a67587a3a2735273a07375a1a471a051a341)) = box27686_3_gram731_run0 := by decide +kernel

private def box27686_3_gram731_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram731_run0.bind (run row27686Orientation.signs 12 0x98b696759783987396719571862176219740914021a761a5))).map Grid.toRows)
private def box27686_3_gram731_run32 : Option (Grid 12) := box27686_3_gram731_run32Rows.map Grid.ofRows
private theorem box27686_3_gram731_run32_eq : (box27686_3_gram731_run0.bind (run row27686Orientation.signs 12 0x98b696759783987396719571862176219740914021a761a5)) = box27686_3_gram731_run32 := by decide +kernel

private theorem box27686_3_gram731_run : box27686_3_gram729_right.bind (run row27686Orientation.signs 44 0x98b696759783987396719571862176219740914021a761a597a387a382a390a38193a983a273827321737653914363525371a3414031a62132a0a940984084a743a721a761a5a67587a3a2735273a07375a1a471a051a341) = box27686_3_gram731_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x98b696759783987396719571862176219740914021a761a597a387a382a390a38193a983a273827321737653914363525371a3414031a62132a0a940984084a743a721a761a5a67587a3a2735273a07375a1a471a051a341 box27686_3_gram731_run0_eq (box27686_3_gram731_run32_eq)

def box27686_3_gram731 : Tree 12 := .close 44 0x98b696759783987396719571862176219740914021a761a597a387a382a390a38193a983a273827321737653914363525371a3414031a62132a0a940984084a743a721a761a5a67587a3a2735273a07375a1a471a051a341
private theorem box27686_3_gram731_checked : box27686_3_gram731.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram729_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram731_run (by decide +kernel)

def box27686_3_gram729 : Tree 12 := .split 16 0x849398402173a073807363724031327084a787a35073a471a371537143717031 1 10 (145367422040525) box27686_3_gram730 box27686_3_gram731
private theorem box27686_3_gram729_checked : box27686_3_gram729.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram725_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram729_run box27686_3_gram729_left_eq box27686_3_gram729_right_eq box27686_3_gram730_checked box27686_3_gram731_checked

def box27686_3_gram725 : Tree 12 := .split 0 0x0 1 7 (-74376222546302) box27686_3_gram726 box27686_3_gram729
private theorem box27686_3_gram725_checked : box27686_3_gram725.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram724_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram725_run box27686_3_gram725_left_eq box27686_3_gram725_right_eq box27686_3_gram726_checked box27686_3_gram729_checked

private def box27686_3_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram724_right.bind (run row27686Orientation.signs 5 0xa0514031507397534371))).map Grid.toRows)
private def box27686_3_gram732_run0 : Option (Grid 12) := box27686_3_gram732_run0Rows.map Grid.ofRows
private theorem box27686_3_gram732_run0_eq : (box27686_3_gram724_right.bind (run row27686Orientation.signs 5 0xa0514031507397534371)) = box27686_3_gram732_run0 := by decide +kernel

private theorem box27686_3_gram732_run : box27686_3_gram724_right.bind (run row27686Orientation.signs 5 0xa0514031507397534371) = box27686_3_gram732_run0 :=
  box27686_3_gram732_run0_eq

private def box27686_3_gram732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram732_run0 0 0 1 7 (-74376222546302) false).map Grid.toRows)
private def box27686_3_gram732_left : Option (Grid 12) := box27686_3_gram732_leftRows.map Grid.ofRows
private theorem box27686_3_gram732_left_eq : splitChild? row27686Orientation.signs box27686_3_gram732_run0 0 0 1 7 (-74376222546302) false = box27686_3_gram732_left := by decide +kernel

private def box27686_3_gram732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram732_run0 0 0 1 7 (-74376222546302) true).map Grid.toRows)
private def box27686_3_gram732_right : Option (Grid 12) := box27686_3_gram732_rightRows.map Grid.ofRows
private theorem box27686_3_gram732_right_eq : splitChild? row27686Orientation.signs box27686_3_gram732_run0 0 0 1 7 (-74376222546302) true = box27686_3_gram732_right := by decide +kernel

private def box27686_3_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram732_left.bind (run row27686Orientation.signs 32 0x926596a395a3a693a983a653a38295629671826176216321762086b963b960a996b8b39861a59672a621862192a082a0a940984082a761a597838073765363728741a62184a061a587a392a38193a9839873a27352732173a073807332709140a37587a3849376539543637253717051a3415031403198a03270a9409840974084a7a37587a38493a0738073914375a1a471a37153714371327175317031))).map Grid.toRows)
private def box27686_3_gram733_run0 : Option (Grid 12) := box27686_3_gram733_run0Rows.map Grid.ofRows
private theorem box27686_3_gram733_run0_eq : (box27686_3_gram732_left.bind (run row27686Orientation.signs 32 0x926596a395a3a693a983a653a38295629671826176216321762086b963b960a996b8b39861a59672a621862192a082a0a940984082a761a597838073765363728741a62184a061a587a392a38193a9839873a27352732173a073807332709140a37587a3849376539543637253717051a3415031403198a03270a9409840974084a7a37587a38493a0738073914375a1a471a37153714371327175317031)) = box27686_3_gram733_run0 := by decide +kernel

private def box27686_3_gram733_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram733_run0.bind (run row27686Orientation.signs 32 0x926596a395a3a693a983a653a38295629671826176216321762086b963b960a996b8b39861a59672a621862192a082a0a940984082a761a597838073765363728741a62184a061a587a392a38193a9839873a27352732173a07380733270))).map Grid.toRows)
private def box27686_3_gram733_run32 : Option (Grid 12) := box27686_3_gram733_run32Rows.map Grid.ofRows
private theorem box27686_3_gram733_run32_eq : (box27686_3_gram733_run0.bind (run row27686Orientation.signs 32 0x926596a395a3a693a983a653a38295629671826176216321762086b963b960a996b8b39861a59672a621862192a082a0a940984082a761a597838073765363728741a62184a061a587a392a38193a9839873a27352732173a07380733270)) = box27686_3_gram733_run32 := by decide +kernel

private def box27686_3_gram733_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram733_run32.bind (run row27686Orientation.signs 15 0x926596a395a3a693a983a653a38295629671826176216321762086b963b9))).map Grid.toRows)
private def box27686_3_gram733_run64 : Option (Grid 12) := box27686_3_gram733_run64Rows.map Grid.ofRows
private theorem box27686_3_gram733_run64_eq : (box27686_3_gram733_run32.bind (run row27686Orientation.signs 15 0x926596a395a3a693a983a653a38295629671826176216321762086b963b9)) = box27686_3_gram733_run64 := by decide +kernel

private theorem box27686_3_gram733_run : box27686_3_gram732_left.bind (run row27686Orientation.signs 79 0x926596a395a3a693a983a653a38295629671826176216321762086b963b960a996b8b39861a59672a621862192a082a0a940984082a761a597838073765363728741a62184a061a587a392a38193a9839873a27352732173a073807332709140a37587a3849376539543637253717051a3415031403198a03270a9409840974084a7a37587a38493a0738073914375a1a471a37153714371327175317031) = box27686_3_gram733_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x926596a395a3a693a983a653a38295629671826176216321762086b963b960a996b8b39861a59672a621862192a082a0a940984082a761a597838073765363728741a62184a061a587a392a38193a9839873a27352732173a073807332709140a37587a3849376539543637253717051a3415031403198a03270a9409840974084a7a37587a38493a0738073914375a1a471a37153714371327175317031 box27686_3_gram733_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x926596a395a3a693a983a653a38295629671826176216321762086b963b960a996b8b39861a59672a621862192a082a0a940984082a761a597838073765363728741a62184a061a587a392a38193a9839873a27352732173a07380733270 box27686_3_gram733_run32_eq (box27686_3_gram733_run64_eq))

def box27686_3_gram733 : Tree 12 := .close 79 0x926596a395a3a693a983a653a38295629671826176216321762086b963b960a996b8b39861a59672a621862192a082a0a940984082a761a597838073765363728741a62184a061a587a392a38193a9839873a27352732173a073807332709140a37587a3849376539543637253717051a3415031403198a03270a9409840974084a7a37587a38493a0738073914375a1a471a37153714371327175317031
private theorem box27686_3_gram733_checked : box27686_3_gram733.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram732_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram733_run (by decide +kernel)

private def box27686_3_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram732_right.bind (run row27686Orientation.signs 17 0x87418493403198a084a03270a940984084a787a38493a0738073a471a37143717031))).map Grid.toRows)
private def box27686_3_gram734_run0 : Option (Grid 12) := box27686_3_gram734_run0Rows.map Grid.ofRows
private theorem box27686_3_gram734_run0_eq : (box27686_3_gram732_right.bind (run row27686Orientation.signs 17 0x87418493403198a084a03270a940984084a787a38493a0738073a471a37143717031)) = box27686_3_gram734_run0 := by decide +kernel

private theorem box27686_3_gram734_run : box27686_3_gram732_right.bind (run row27686Orientation.signs 17 0x87418493403198a084a03270a940984084a787a38493a0738073a471a37143717031) = box27686_3_gram734_run0 :=
  box27686_3_gram734_run0_eq

private def box27686_3_gram734_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram734_run0 0 0 1 10 (145367422040525) false).map Grid.toRows)
private def box27686_3_gram734_left : Option (Grid 12) := box27686_3_gram734_leftRows.map Grid.ofRows
private theorem box27686_3_gram734_left_eq : splitChild? row27686Orientation.signs box27686_3_gram734_run0 0 0 1 10 (145367422040525) false = box27686_3_gram734_left := by decide +kernel

private def box27686_3_gram734_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram734_run0 0 0 1 10 (145367422040525) true).map Grid.toRows)
private def box27686_3_gram734_right : Option (Grid 12) := box27686_3_gram734_rightRows.map Grid.ofRows
private theorem box27686_3_gram734_right_eq : splitChild? row27686Orientation.signs box27686_3_gram734_run0 0 0 1 10 (145367422040525) true = box27686_3_gram734_right := by decide +kernel

private def box27686_3_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram734_left.bind (run row27686Orientation.signs 31 0x52b6b2a3b573a2735273b792a34192a0a490a9409740b39843a7b79498a390a3a983a3414031a940984084a743a797a387a380a3a27375a1a471a371a051))).map Grid.toRows)
private def box27686_3_gram735_run0 : Option (Grid 12) := box27686_3_gram735_run0Rows.map Grid.ofRows
private theorem box27686_3_gram735_run0_eq : (box27686_3_gram734_left.bind (run row27686Orientation.signs 31 0x52b6b2a3b573a2735273b792a34192a0a490a9409740b39843a7b79498a390a3a983a3414031a940984084a743a797a387a380a3a27375a1a471a371a051)) = box27686_3_gram735_run0 := by decide +kernel

private theorem box27686_3_gram735_run : box27686_3_gram734_left.bind (run row27686Orientation.signs 31 0x52b6b2a3b573a2735273b792a34192a0a490a9409740b39843a7b79498a390a3a983a3414031a940984084a743a797a387a380a3a27375a1a471a371a051) = box27686_3_gram735_run0 :=
  box27686_3_gram735_run0_eq

def box27686_3_gram735 : Tree 12 := .close 31 0x52b6b2a3b573a2735273b792a34192a0a490a9409740b39843a7b79498a390a3a983a3414031a940984084a743a797a387a380a3a27375a1a471a371a051
private theorem box27686_3_gram735_checked : box27686_3_gram735.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram734_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram735_run (by decide +kernel)

private def box27686_3_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram734_right.bind (run row27686Orientation.signs 32 0x98b686a596759783857398439543957187415431a621762184a09740213043a732a761a5217487a390a384938193a273a0738073914376a254715371a3414031a62142a032a0a9409840213084a743a742a732a761a587a3a27375a1a471a051a341))).map Grid.toRows)
private def box27686_3_gram736_run0 : Option (Grid 12) := box27686_3_gram736_run0Rows.map Grid.ofRows
private theorem box27686_3_gram736_run0_eq : (box27686_3_gram734_right.bind (run row27686Orientation.signs 32 0x98b686a596759783857398439543957187415431a621762184a09740213043a732a761a5217487a390a384938193a273a0738073914376a254715371a3414031a62142a032a0a9409840213084a743a742a732a761a587a3a27375a1a471a051a341)) = box27686_3_gram736_run0 := by decide +kernel

private def box27686_3_gram736_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram736_run0.bind (run row27686Orientation.signs 17 0x98b686a596759783857398439543957187415431a621762184a09740213043a732a7))).map Grid.toRows)
private def box27686_3_gram736_run32 : Option (Grid 12) := box27686_3_gram736_run32Rows.map Grid.ofRows
private theorem box27686_3_gram736_run32_eq : (box27686_3_gram736_run0.bind (run row27686Orientation.signs 17 0x98b686a596759783857398439543957187415431a621762184a09740213043a732a7)) = box27686_3_gram736_run32 := by decide +kernel

private theorem box27686_3_gram736_run : box27686_3_gram734_right.bind (run row27686Orientation.signs 49 0x98b686a596759783857398439543957187415431a621762184a09740213043a732a761a5217487a390a384938193a273a0738073914376a254715371a3414031a62142a032a0a9409840213084a743a742a732a761a587a3a27375a1a471a051a341) = box27686_3_gram736_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x98b686a596759783857398439543957187415431a621762184a09740213043a732a761a5217487a390a384938193a273a0738073914376a254715371a3414031a62142a032a0a9409840213084a743a742a732a761a587a3a27375a1a471a051a341 box27686_3_gram736_run0_eq (box27686_3_gram736_run32_eq)

def box27686_3_gram736 : Tree 12 := .close 49 0x98b686a596759783857398439543957187415431a621762184a09740213043a732a761a5217487a390a384938193a273a0738073914376a254715371a3414031a62142a032a0a9409840213084a743a742a732a761a587a3a27375a1a471a051a341
private theorem box27686_3_gram736_checked : box27686_3_gram736.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram734_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram736_run (by decide +kernel)

def box27686_3_gram734 : Tree 12 := .split 17 0x87418493403198a084a03270a940984084a787a38493a0738073a471a37143717031 1 10 (145367422040525) box27686_3_gram735 box27686_3_gram736
private theorem box27686_3_gram734_checked : box27686_3_gram734.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram732_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram734_run box27686_3_gram734_left_eq box27686_3_gram734_right_eq box27686_3_gram735_checked box27686_3_gram736_checked

def box27686_3_gram732 : Tree 12 := .split 5 0xa0514031507397534371 1 7 (-74376222546302) box27686_3_gram733 box27686_3_gram734
private theorem box27686_3_gram732_checked : box27686_3_gram732.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram724_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram732_run box27686_3_gram732_left_eq box27686_3_gram732_right_eq box27686_3_gram733_checked box27686_3_gram734_checked

def box27686_3_gram724 : Tree 12 := .split 2 0x923075a1 3 7 (71240777592911) box27686_3_gram725 box27686_3_gram732
private theorem box27686_3_gram724_checked : box27686_3_gram724.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram716_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram724_run box27686_3_gram724_left_eq box27686_3_gram724_right_eq box27686_3_gram725_checked box27686_3_gram732_checked

def box27686_3_gram716 : Tree 12 := .split 6 0x4351a9419541a47154717031 1 10 (133535555458154) box27686_3_gram717 box27686_3_gram724
private theorem box27686_3_gram716_checked : box27686_3_gram716.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram708_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram716_run box27686_3_gram716_left_eq box27686_3_gram716_right_eq box27686_3_gram717_checked box27686_3_gram724_checked

def box27686_3_gram708 : Tree 12 := .split 0 0x0 1 7 (-86208089128673) box27686_3_gram709 box27686_3_gram716
theorem box27686_3_gram708_checked : box27686_3_gram708.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram707_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram708_run box27686_3_gram708_left_eq box27686_3_gram708_right_eq box27686_3_gram709_checked box27686_3_gram716_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
