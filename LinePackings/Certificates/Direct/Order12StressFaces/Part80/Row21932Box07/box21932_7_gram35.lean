module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box07.Bounds

/-! # Gram checks for row 21932 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram15_right.bind (run row21932Orientation.signs 24 0x803282718132827175328132713270328271823173215321213032108132827121303210213032102130321021303210))).map Grid.toRows)
private def box21932_7_gram35_run0 : Option (Grid 12) := box21932_7_gram35_run0Rows.map Grid.ofRows
private theorem box21932_7_gram35_run0_eq : (box21932_7_gram15_right.bind (run row21932Orientation.signs 24 0x803282718132827175328132713270328271823173215321213032108132827121303210213032102130321021303210)) = box21932_7_gram35_run0 := by decide +kernel

private theorem box21932_7_gram35_run : box21932_7_gram15_right.bind (run row21932Orientation.signs 24 0x803282718132827175328132713270328271823173215321213032108132827121303210213032102130321021303210) = box21932_7_gram35_run0 :=
  box21932_7_gram35_run0_eq

private def box21932_7_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_7_gram35_run0 0 0 2 4 (-85085031512430) false).map Grid.toRows)
private def box21932_7_gram35_left : Option (Grid 12) := box21932_7_gram35_leftRows.map Grid.ofRows
private theorem box21932_7_gram35_left_eq : splitChild? row21932Orientation.signs box21932_7_gram35_run0 0 0 2 4 (-85085031512430) false = box21932_7_gram35_left := by decide +kernel

private def box21932_7_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_7_gram35_run0 0 0 2 4 (-85085031512430) true).map Grid.toRows)
private def box21932_7_gram35_right : Option (Grid 12) := box21932_7_gram35_rightRows.map Grid.ofRows
private theorem box21932_7_gram35_right_eq : splitChild? row21932Orientation.signs box21932_7_gram35_run0 0 0 2 4 (-85085031512430) true = box21932_7_gram35_right := by decide +kernel

private def box21932_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram35_left.bind (run row21932Orientation.signs 9 0x9210a2749163a74363724372764261424321))).map Grid.toRows)
private def box21932_7_gram36_run0 : Option (Grid 12) := box21932_7_gram36_run0Rows.map Grid.ofRows
private theorem box21932_7_gram36_run0_eq : (box21932_7_gram35_left.bind (run row21932Orientation.signs 9 0x9210a2749163a74363724372764261424321)) = box21932_7_gram36_run0 := by decide +kernel

private theorem box21932_7_gram36_run : box21932_7_gram35_left.bind (run row21932Orientation.signs 9 0x9210a2749163a74363724372764261424321) = box21932_7_gram36_run0 :=
  box21932_7_gram36_run0_eq

private def box21932_7_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_7_gram36_run0 0 0 2 4 (-95741436519038) false).map Grid.toRows)
private def box21932_7_gram36_left : Option (Grid 12) := box21932_7_gram36_leftRows.map Grid.ofRows
private theorem box21932_7_gram36_left_eq : splitChild? row21932Orientation.signs box21932_7_gram36_run0 0 0 2 4 (-95741436519038) false = box21932_7_gram36_left := by decide +kernel

private def box21932_7_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_7_gram36_run0 0 0 2 4 (-95741436519038) true).map Grid.toRows)
private def box21932_7_gram36_right : Option (Grid 12) := box21932_7_gram36_rightRows.map Grid.ofRows
private theorem box21932_7_gram36_right_eq : splitChild? row21932Orientation.signs box21932_7_gram36_run0 0 0 2 4 (-95741436519038) true = box21932_7_gram36_right := by decide +kernel

private def box21932_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram36_left.bind (run row21932Orientation.signs 32 0xa396a9b5a6749573a753a532976095baa5b9a9b59573a25397627042a5324031a9609760921095baa5b9a086a9b5869395739163a24343a297627042a532987140316190a9609760921095baa086a9b5869395739163a24343a297627042a532987140316190a9609760921095baa086a9b5869395739163a24343a29762a3427042a5329871957140316190a96097609260916061409210a086a674a2749163a743a2438672637243726172607297627642a3426142a042704240314321))).map Grid.toRows)
private def box21932_7_gram37_run0 : Option (Grid 12) := box21932_7_gram37_run0Rows.map Grid.ofRows
private theorem box21932_7_gram37_run0_eq : (box21932_7_gram36_left.bind (run row21932Orientation.signs 32 0xa396a9b5a6749573a753a532976095baa5b9a9b59573a25397627042a5324031a9609760921095baa5b9a086a9b5869395739163a24343a297627042a532987140316190a9609760921095baa086a9b5869395739163a24343a297627042a532987140316190a9609760921095baa086a9b5869395739163a24343a29762a3427042a5329871957140316190a96097609260916061409210a086a674a2749163a743a2438672637243726172607297627642a3426142a042704240314321)) = box21932_7_gram37_run0 := by decide +kernel

private def box21932_7_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram37_run0.bind (run row21932Orientation.signs 32 0xa396a9b5a6749573a753a532976095baa5b9a9b59573a25397627042a5324031a9609760921095baa5b9a086a9b5869395739163a24343a297627042a532987140316190a9609760921095baa086a9b5869395739163a24343a297627042a532987140316190a9609760921095baa086a9b5869395739163a24343a29762))).map Grid.toRows)
private def box21932_7_gram37_run32 : Option (Grid 12) := box21932_7_gram37_run32Rows.map Grid.ofRows
private theorem box21932_7_gram37_run32_eq : (box21932_7_gram37_run0.bind (run row21932Orientation.signs 32 0xa396a9b5a6749573a753a532976095baa5b9a9b59573a25397627042a5324031a9609760921095baa5b9a086a9b5869395739163a24343a297627042a532987140316190a9609760921095baa086a9b5869395739163a24343a297627042a532987140316190a9609760921095baa086a9b5869395739163a24343a29762)) = box21932_7_gram37_run32 := by decide +kernel

private def box21932_7_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram37_run32.bind (run row21932Orientation.signs 31 0xa396a9b5a6749573a753a532976095baa5b9a9b59573a25397627042a5324031a9609760921095baa5b9a086a9b5869395739163a24343a297627042a532))).map Grid.toRows)
private def box21932_7_gram37_run64 : Option (Grid 12) := box21932_7_gram37_run64Rows.map Grid.ofRows
private theorem box21932_7_gram37_run64_eq : (box21932_7_gram37_run32.bind (run row21932Orientation.signs 31 0xa396a9b5a6749573a753a532976095baa5b9a9b59573a25397627042a5324031a9609760921095baa5b9a086a9b5869395739163a24343a297627042a532)) = box21932_7_gram37_run64 := by decide +kernel

private theorem box21932_7_gram37_run : box21932_7_gram36_left.bind (run row21932Orientation.signs 95 0xa396a9b5a6749573a753a532976095baa5b9a9b59573a25397627042a5324031a9609760921095baa5b9a086a9b5869395739163a24343a297627042a532987140316190a9609760921095baa086a9b5869395739163a24343a297627042a532987140316190a9609760921095baa086a9b5869395739163a24343a29762a3427042a5329871957140316190a96097609260916061409210a086a674a2749163a743a2438672637243726172607297627642a3426142a042704240314321) = box21932_7_gram37_run64 :=
  run_from_eq row21932Orientation.signs 32 63 0xa396a9b5a6749573a753a532976095baa5b9a9b59573a25397627042a5324031a9609760921095baa5b9a086a9b5869395739163a24343a297627042a532987140316190a9609760921095baa086a9b5869395739163a24343a297627042a532987140316190a9609760921095baa086a9b5869395739163a24343a29762a3427042a5329871957140316190a96097609260916061409210a086a674a2749163a743a2438672637243726172607297627642a3426142a042704240314321 box21932_7_gram37_run0_eq (run_from_eq row21932Orientation.signs 32 31 0xa396a9b5a6749573a753a532976095baa5b9a9b59573a25397627042a5324031a9609760921095baa5b9a086a9b5869395739163a24343a297627042a532987140316190a9609760921095baa086a9b5869395739163a24343a297627042a532987140316190a9609760921095baa086a9b5869395739163a24343a29762 box21932_7_gram37_run32_eq (box21932_7_gram37_run64_eq))

def box21932_7_gram37 : Tree 12 := .close 95 0xa396a9b5a6749573a753a532976095baa5b9a9b59573a25397627042a5324031a9609760921095baa5b9a086a9b5869395739163a24343a297627042a532987140316190a9609760921095baa086a9b5869395739163a24343a297627042a532987140316190a9609760921095baa086a9b5869395739163a24343a29762a3427042a5329871957140316190a96097609260916061409210a086a674a2749163a743a2438672637243726172607297627642a3426142a042704240314321
private theorem box21932_7_gram37_checked : box21932_7_gram37.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram36_left = true :=
  Tree.checkToFrom_close_eq box21932_7_gram37_run (by decide +kernel)

private def box21932_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram36_right.bind (run row21932Orientation.signs 7 0x6172607297627642714270425432))).map Grid.toRows)
private def box21932_7_gram38_run0 : Option (Grid 12) := box21932_7_gram38_run0Rows.map Grid.ofRows
private theorem box21932_7_gram38_run0_eq : (box21932_7_gram36_right.bind (run row21932Orientation.signs 7 0x6172607297627642714270425432)) = box21932_7_gram38_run0 := by decide +kernel

private theorem box21932_7_gram38_run : box21932_7_gram36_right.bind (run row21932Orientation.signs 7 0x6172607297627642714270425432) = box21932_7_gram38_run0 :=
  box21932_7_gram38_run0_eq

private def box21932_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_7_gram38_run0 0 0 1 2 (92165845478062) false).map Grid.toRows)
private def box21932_7_gram38_left : Option (Grid 12) := box21932_7_gram38_leftRows.map Grid.ofRows
private theorem box21932_7_gram38_left_eq : splitChild? row21932Orientation.signs box21932_7_gram38_run0 0 0 1 2 (92165845478062) false = box21932_7_gram38_left := by decide +kernel

private def box21932_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_7_gram38_run0 0 0 1 2 (92165845478062) true).map Grid.toRows)
private def box21932_7_gram38_right : Option (Grid 12) := box21932_7_gram38_rightRows.map Grid.ofRows
private theorem box21932_7_gram38_right_eq : splitChild? row21932Orientation.signs box21932_7_gram38_run0 0 0 1 2 (92165845478062) true = box21932_7_gram38_right := by decide +kernel

private def box21932_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram38_left.bind (run row21932Orientation.signs 32 0x605465935493659095baa5b9a587a9b5a753a5328532a960a24095baa5b9a9b5a054a96095baa5b9a086a9b5a53280328671957182719761a960a086869395439143a342a042753281328032987186718571827197619460a674a274716486939163a743a24363726542734261427532813282314031542173215321432150213210))).map Grid.toRows)
private def box21932_7_gram39_run0 : Option (Grid 12) := box21932_7_gram39_run0Rows.map Grid.ofRows
private theorem box21932_7_gram39_run0_eq : (box21932_7_gram38_left.bind (run row21932Orientation.signs 32 0x605465935493659095baa5b9a587a9b5a753a5328532a960a24095baa5b9a9b5a054a96095baa5b9a086a9b5a53280328671957182719761a960a086869395439143a342a042753281328032987186718571827197619460a674a274716486939163a743a24363726542734261427532813282314031542173215321432150213210)) = box21932_7_gram39_run0 := by decide +kernel

private def box21932_7_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram39_run0.bind (run row21932Orientation.signs 32 0x605465935493659095baa5b9a587a9b5a753a5328532a960a24095baa5b9a9b5a054a96095baa5b9a086a9b5a53280328671957182719761a960a086869395439143))).map Grid.toRows)
private def box21932_7_gram39_run32 : Option (Grid 12) := box21932_7_gram39_run32Rows.map Grid.ofRows
private theorem box21932_7_gram39_run32_eq : (box21932_7_gram39_run0.bind (run row21932Orientation.signs 32 0x605465935493659095baa5b9a587a9b5a753a5328532a960a24095baa5b9a9b5a054a96095baa5b9a086a9b5a53280328671957182719761a960a086869395439143)) = box21932_7_gram39_run32 := by decide +kernel

private def box21932_7_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram39_run32.bind (run row21932Orientation.signs 1 0x6054))).map Grid.toRows)
private def box21932_7_gram39_run64 : Option (Grid 12) := box21932_7_gram39_run64Rows.map Grid.ofRows
private theorem box21932_7_gram39_run64_eq : (box21932_7_gram39_run32.bind (run row21932Orientation.signs 1 0x6054)) = box21932_7_gram39_run64 := by decide +kernel

private theorem box21932_7_gram39_run : box21932_7_gram38_left.bind (run row21932Orientation.signs 65 0x605465935493659095baa5b9a587a9b5a753a5328532a960a24095baa5b9a9b5a054a96095baa5b9a086a9b5a53280328671957182719761a960a086869395439143a342a042753281328032987186718571827197619460a674a274716486939163a743a24363726542734261427532813282314031542173215321432150213210) = box21932_7_gram39_run64 :=
  run_from_eq row21932Orientation.signs 32 33 0x605465935493659095baa5b9a587a9b5a753a5328532a960a24095baa5b9a9b5a054a96095baa5b9a086a9b5a53280328671957182719761a960a086869395439143a342a042753281328032987186718571827197619460a674a274716486939163a743a24363726542734261427532813282314031542173215321432150213210 box21932_7_gram39_run0_eq (run_from_eq row21932Orientation.signs 32 1 0x605465935493659095baa5b9a587a9b5a753a5328532a960a24095baa5b9a9b5a054a96095baa5b9a086a9b5a53280328671957182719761a960a086869395439143 box21932_7_gram39_run32_eq (box21932_7_gram39_run64_eq))

def box21932_7_gram39 : Tree 12 := .close 65 0x605465935493659095baa5b9a587a9b5a753a5328532a960a24095baa5b9a9b5a054a96095baa5b9a086a9b5a53280328671957182719761a960a086869395439143a342a042753281328032987186718571827197619460a674a274716486939163a743a24363726542734261427532813282314031542173215321432150213210
private theorem box21932_7_gram39_checked : box21932_7_gram39.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram38_left = true :=
  Tree.checkToFrom_close_eq box21932_7_gram39_run (by decide +kernel)

private def box21932_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram38_right.bind (run row21932Orientation.signs 32 0x95baa5b9a9b59573a5327532976173215321a9603210a086a674a274a054a5739163a743a243a043867263726172a342714261425421732143215021402121303210))).map Grid.toRows)
private def box21932_7_gram40_run0 : Option (Grid 12) := box21932_7_gram40_run0Rows.map Grid.ofRows
private theorem box21932_7_gram40_run0_eq : (box21932_7_gram38_right.bind (run row21932Orientation.signs 32 0x95baa5b9a9b59573a5327532976173215321a9603210a086a674a274a054a5739163a743a243a043867263726172a342714261425421732143215021402121303210)) = box21932_7_gram40_run0 := by decide +kernel

private def box21932_7_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram40_run0.bind (run row21932Orientation.signs 1 0x95ba))).map Grid.toRows)
private def box21932_7_gram40_run32 : Option (Grid 12) := box21932_7_gram40_run32Rows.map Grid.ofRows
private theorem box21932_7_gram40_run32_eq : (box21932_7_gram40_run0.bind (run row21932Orientation.signs 1 0x95ba)) = box21932_7_gram40_run32 := by decide +kernel

private theorem box21932_7_gram40_run : box21932_7_gram38_right.bind (run row21932Orientation.signs 33 0x95baa5b9a9b59573a5327532976173215321a9603210a086a674a274a054a5739163a743a243a043867263726172a342714261425421732143215021402121303210) = box21932_7_gram40_run32 :=
  run_from_eq row21932Orientation.signs 32 1 0x95baa5b9a9b59573a5327532976173215321a9603210a086a674a274a054a5739163a743a243a043867263726172a342714261425421732143215021402121303210 box21932_7_gram40_run0_eq (box21932_7_gram40_run32_eq)

def box21932_7_gram40 : Tree 12 := .close 33 0x95baa5b9a9b59573a5327532976173215321a9603210a086a674a274a054a5739163a743a243a043867263726172a342714261425421732143215021402121303210
private theorem box21932_7_gram40_checked : box21932_7_gram40.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram38_right = true :=
  Tree.checkToFrom_close_eq box21932_7_gram40_run (by decide +kernel)

def box21932_7_gram38 : Tree 12 := .split 7 0x6172607297627642714270425432 1 2 (92165845478062) box21932_7_gram39 box21932_7_gram40
private theorem box21932_7_gram38_checked : box21932_7_gram38.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram36_right = true :=
  Tree.checkToFrom_split_eq box21932_7_gram38_run box21932_7_gram38_left_eq box21932_7_gram38_right_eq box21932_7_gram39_checked box21932_7_gram40_checked

def box21932_7_gram36 : Tree 12 := .split 9 0x9210a2749163a74363724372764261424321 2 4 (-95741436519038) box21932_7_gram37 box21932_7_gram38
private theorem box21932_7_gram36_checked : box21932_7_gram36.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram35_left = true :=
  Tree.checkToFrom_split_eq box21932_7_gram36_run box21932_7_gram36_left_eq box21932_7_gram36_right_eq box21932_7_gram37_checked box21932_7_gram38_checked

private def box21932_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram35_right.bind (run row21932Orientation.signs 3 0x543140314321))).map Grid.toRows)
private def box21932_7_gram41_run0 : Option (Grid 12) := box21932_7_gram41_run0Rows.map Grid.ofRows
private theorem box21932_7_gram41_run0_eq : (box21932_7_gram35_right.bind (run row21932Orientation.signs 3 0x543140314321)) = box21932_7_gram41_run0 := by decide +kernel

private theorem box21932_7_gram41_run : box21932_7_gram35_right.bind (run row21932Orientation.signs 3 0x543140314321) = box21932_7_gram41_run0 :=
  box21932_7_gram41_run0_eq

private def box21932_7_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_7_gram41_run0 0 0 2 4 (-74428626505822) false).map Grid.toRows)
private def box21932_7_gram41_left : Option (Grid 12) := box21932_7_gram41_leftRows.map Grid.ofRows
private theorem box21932_7_gram41_left_eq : splitChild? row21932Orientation.signs box21932_7_gram41_run0 0 0 2 4 (-74428626505822) false = box21932_7_gram41_left := by decide +kernel

private def box21932_7_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_7_gram41_run0 0 0 2 4 (-74428626505822) true).map Grid.toRows)
private def box21932_7_gram41_right : Option (Grid 12) := box21932_7_gram41_rightRows.map Grid.ofRows
private theorem box21932_7_gram41_right_eq : splitChild? row21932Orientation.signs box21932_7_gram41_run0 0 0 2 4 (-74428626505822) true = box21932_7_gram41_right := by decide +kernel

private def box21932_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram41_left.bind (run row21932Orientation.signs 6 0xa27461729762764271429240))).map Grid.toRows)
private def box21932_7_gram42_run0 : Option (Grid 12) := box21932_7_gram42_run0Rows.map Grid.ofRows
private theorem box21932_7_gram42_run0_eq : (box21932_7_gram41_left.bind (run row21932Orientation.signs 6 0xa27461729762764271429240)) = box21932_7_gram42_run0 := by decide +kernel

private theorem box21932_7_gram42_run : box21932_7_gram41_left.bind (run row21932Orientation.signs 6 0xa27461729762764271429240) = box21932_7_gram42_run0 :=
  box21932_7_gram42_run0_eq

private def box21932_7_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_7_gram42_run0 0 0 1 2 (92165845478062) false).map Grid.toRows)
private def box21932_7_gram42_left : Option (Grid 12) := box21932_7_gram42_leftRows.map Grid.ofRows
private theorem box21932_7_gram42_left_eq : splitChild? row21932Orientation.signs box21932_7_gram42_run0 0 0 1 2 (92165845478062) false = box21932_7_gram42_left := by decide +kernel

private def box21932_7_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_7_gram42_run0 0 0 1 2 (92165845478062) true).map Grid.toRows)
private def box21932_7_gram42_right : Option (Grid 12) := box21932_7_gram42_rightRows.map Grid.ofRows
private theorem box21932_7_gram42_right_eq : splitChild? row21932Orientation.signs box21932_7_gram42_run0 0 0 1 2 (92165845478062) true = box21932_7_gram42_right := by decide +kernel

private def box21932_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram42_left.bind (run row21932Orientation.signs 32 0xa960a587a086a0548532827194609510a587a086924390437532813280328671857182719460a743867260727342714261427042753281324051542173215321432150213210))).map Grid.toRows)
private def box21932_7_gram43_run0 : Option (Grid 12) := box21932_7_gram43_run0Rows.map Grid.ofRows
private theorem box21932_7_gram43_run0_eq : (box21932_7_gram42_left.bind (run row21932Orientation.signs 32 0xa960a587a086a0548532827194609510a587a086924390437532813280328671857182719460a743867260727342714261427042753281324051542173215321432150213210)) = box21932_7_gram43_run0 := by decide +kernel

private def box21932_7_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram43_run0.bind (run row21932Orientation.signs 3 0xa960a587a086))).map Grid.toRows)
private def box21932_7_gram43_run32 : Option (Grid 12) := box21932_7_gram43_run32Rows.map Grid.ofRows
private theorem box21932_7_gram43_run32_eq : (box21932_7_gram43_run0.bind (run row21932Orientation.signs 3 0xa960a587a086)) = box21932_7_gram43_run32 := by decide +kernel

private theorem box21932_7_gram43_run : box21932_7_gram42_left.bind (run row21932Orientation.signs 35 0xa960a587a086a0548532827194609510a587a086924390437532813280328671857182719460a743867260727342714261427042753281324051542173215321432150213210) = box21932_7_gram43_run32 :=
  run_from_eq row21932Orientation.signs 32 3 0xa960a587a086a0548532827194609510a587a086924390437532813280328671857182719460a743867260727342714261427042753281324051542173215321432150213210 box21932_7_gram43_run0_eq (box21932_7_gram43_run32_eq)

private def box21932_7_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_7_gram43_run32 0 0 2 4 (-79756829009126) false).map Grid.toRows)
private def box21932_7_gram43_left : Option (Grid 12) := box21932_7_gram43_leftRows.map Grid.ofRows
private theorem box21932_7_gram43_left_eq : splitChild? row21932Orientation.signs box21932_7_gram43_run32 0 0 2 4 (-79756829009126) false = box21932_7_gram43_left := by decide +kernel

private def box21932_7_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_7_gram43_run32 0 0 2 4 (-79756829009126) true).map Grid.toRows)
private def box21932_7_gram43_right : Option (Grid 12) := box21932_7_gram43_rightRows.map Grid.ofRows
private theorem box21932_7_gram43_right_eq : splitChild? row21932Orientation.signs box21932_7_gram43_run32 0 0 2 4 (-79756829009126) true = box21932_7_gram43_right := by decide +kernel

private def box21932_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram43_left.bind (run row21932Orientation.signs 32 0x9453946095baa5b9a587a9b5a78495439043853275328432957185718271a9609460a5b9a587a086a9b5a6747164a054a7439543904386726072976276427342614270424051542143219240))).map Grid.toRows)
private def box21932_7_gram44_run0 : Option (Grid 12) := box21932_7_gram44_run0Rows.map Grid.ofRows
private theorem box21932_7_gram44_run0_eq : (box21932_7_gram43_left.bind (run row21932Orientation.signs 32 0x9453946095baa5b9a587a9b5a78495439043853275328432957185718271a9609460a5b9a587a086a9b5a6747164a054a7439543904386726072976276427342614270424051542143219240)) = box21932_7_gram44_run0 := by decide +kernel

private def box21932_7_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram44_run0.bind (run row21932Orientation.signs 6 0x9453946095baa5b9a587a9b5))).map Grid.toRows)
private def box21932_7_gram44_run32 : Option (Grid 12) := box21932_7_gram44_run32Rows.map Grid.ofRows
private theorem box21932_7_gram44_run32_eq : (box21932_7_gram44_run0.bind (run row21932Orientation.signs 6 0x9453946095baa5b9a587a9b5)) = box21932_7_gram44_run32 := by decide +kernel

private theorem box21932_7_gram44_run : box21932_7_gram43_left.bind (run row21932Orientation.signs 38 0x9453946095baa5b9a587a9b5a78495439043853275328432957185718271a9609460a5b9a587a086a9b5a6747164a054a7439543904386726072976276427342614270424051542143219240) = box21932_7_gram44_run32 :=
  run_from_eq row21932Orientation.signs 32 6 0x9453946095baa5b9a587a9b5a78495439043853275328432957185718271a9609460a5b9a587a086a9b5a6747164a054a7439543904386726072976276427342614270424051542143219240 box21932_7_gram44_run0_eq (box21932_7_gram44_run32_eq)

def box21932_7_gram44 : Tree 12 := .close 38 0x9453946095baa5b9a587a9b5a78495439043853275328432957185718271a9609460a5b9a587a086a9b5a6747164a054a7439543904386726072976276427342614270424051542143219240
private theorem box21932_7_gram44_checked : box21932_7_gram44.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram43_left = true :=
  Tree.checkToFrom_close_eq box21932_7_gram44_run (by decide +kernel)

private def box21932_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram43_right.bind (run row21932Orientation.signs 32 0xa9b5a974a753975395baa5b9a586a9b5954386718571a960976094609510a5b9a587a086a9b58675a054a74395439043607276426542a3427342714261427042405154214321))).map Grid.toRows)
private def box21932_7_gram45_run0 : Option (Grid 12) := box21932_7_gram45_run0Rows.map Grid.ofRows
private theorem box21932_7_gram45_run0_eq : (box21932_7_gram43_right.bind (run row21932Orientation.signs 32 0xa9b5a974a753975395baa5b9a586a9b5954386718571a960976094609510a5b9a587a086a9b58675a054a74395439043607276426542a3427342714261427042405154214321)) = box21932_7_gram45_run0 := by decide +kernel

private def box21932_7_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram45_run0.bind (run row21932Orientation.signs 3 0xa9b5a974a753))).map Grid.toRows)
private def box21932_7_gram45_run32 : Option (Grid 12) := box21932_7_gram45_run32Rows.map Grid.ofRows
private theorem box21932_7_gram45_run32_eq : (box21932_7_gram45_run0.bind (run row21932Orientation.signs 3 0xa9b5a974a753)) = box21932_7_gram45_run32 := by decide +kernel

private theorem box21932_7_gram45_run : box21932_7_gram43_right.bind (run row21932Orientation.signs 35 0xa9b5a974a753975395baa5b9a586a9b5954386718571a960976094609510a5b9a587a086a9b58675a054a74395439043607276426542a3427342714261427042405154214321) = box21932_7_gram45_run32 :=
  run_from_eq row21932Orientation.signs 32 3 0xa9b5a974a753975395baa5b9a586a9b5954386718571a960976094609510a5b9a587a086a9b58675a054a74395439043607276426542a3427342714261427042405154214321 box21932_7_gram45_run0_eq (box21932_7_gram45_run32_eq)

def box21932_7_gram45 : Tree 12 := .close 35 0xa9b5a974a753975395baa5b9a586a9b5954386718571a960976094609510a5b9a587a086a9b58675a054a74395439043607276426542a3427342714261427042405154214321
private theorem box21932_7_gram45_checked : box21932_7_gram45.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram43_right = true :=
  Tree.checkToFrom_close_eq box21932_7_gram45_run (by decide +kernel)

def box21932_7_gram43 : Tree 12 := .split 35 0xa960a587a086a0548532827194609510a587a086924390437532813280328671857182719460a743867260727342714261427042753281324051542173215321432150213210 2 4 (-79756829009126) box21932_7_gram44 box21932_7_gram45
private theorem box21932_7_gram43_checked : box21932_7_gram43.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram42_left = true :=
  Tree.checkToFrom_split_eq box21932_7_gram43_run box21932_7_gram43_left_eq box21932_7_gram43_right_eq box21932_7_gram44_checked box21932_7_gram45_checked

private def box21932_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram42_right.bind (run row21932Orientation.signs 32 0xa096a9b5a674a054957397539762924095baa5b9a587a9b59573954385327532857182719761732153214321a960946021303210a587a0867385a784a054a5739163a043867263726072a3427142614270428532753284328132703282714051853182315421732153214321502121303210))).map Grid.toRows)
private def box21932_7_gram46_run0 : Option (Grid 12) := box21932_7_gram46_run0Rows.map Grid.ofRows
private theorem box21932_7_gram46_run0_eq : (box21932_7_gram42_right.bind (run row21932Orientation.signs 32 0xa096a9b5a674a054957397539762924095baa5b9a587a9b59573954385327532857182719761732153214321a960946021303210a587a0867385a784a054a5739163a043867263726072a3427142614270428532753284328132703282714051853182315421732153214321502121303210)) = box21932_7_gram46_run0 := by decide +kernel

private def box21932_7_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram46_run0.bind (run row21932Orientation.signs 25 0xa096a9b5a674a054957397539762924095baa5b9a587a9b59573954385327532857182719761732153214321a96094602130))).map Grid.toRows)
private def box21932_7_gram46_run32 : Option (Grid 12) := box21932_7_gram46_run32Rows.map Grid.ofRows
private theorem box21932_7_gram46_run32_eq : (box21932_7_gram46_run0.bind (run row21932Orientation.signs 25 0xa096a9b5a674a054957397539762924095baa5b9a587a9b59573954385327532857182719761732153214321a96094602130)) = box21932_7_gram46_run32 := by decide +kernel

private theorem box21932_7_gram46_run : box21932_7_gram42_right.bind (run row21932Orientation.signs 57 0xa096a9b5a674a054957397539762924095baa5b9a587a9b59573954385327532857182719761732153214321a960946021303210a587a0867385a784a054a5739163a043867263726072a3427142614270428532753284328132703282714051853182315421732153214321502121303210) = box21932_7_gram46_run32 :=
  run_from_eq row21932Orientation.signs 32 25 0xa096a9b5a674a054957397539762924095baa5b9a587a9b59573954385327532857182719761732153214321a960946021303210a587a0867385a784a054a5739163a043867263726072a3427142614270428532753284328132703282714051853182315421732153214321502121303210 box21932_7_gram46_run0_eq (box21932_7_gram46_run32_eq)

def box21932_7_gram46 : Tree 12 := .close 57 0xa096a9b5a674a054957397539762924095baa5b9a587a9b59573954385327532857182719761732153214321a960946021303210a587a0867385a784a054a5739163a043867263726072a3427142614270428532753284328132703282714051853182315421732153214321502121303210
private theorem box21932_7_gram46_checked : box21932_7_gram46.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram42_right = true :=
  Tree.checkToFrom_close_eq box21932_7_gram46_run (by decide +kernel)

def box21932_7_gram42 : Tree 12 := .split 6 0xa27461729762764271429240 1 2 (92165845478062) box21932_7_gram43 box21932_7_gram46
private theorem box21932_7_gram42_checked : box21932_7_gram42.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram41_left = true :=
  Tree.checkToFrom_split_eq box21932_7_gram42_run box21932_7_gram42_left_eq box21932_7_gram42_right_eq box21932_7_gram43_checked box21932_7_gram46_checked

private def box21932_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram41_right.bind (run row21932Orientation.signs 8 0x9460a264a06486726172607276427042))).map Grid.toRows)
private def box21932_7_gram47_run0 : Option (Grid 12) := box21932_7_gram47_run0Rows.map Grid.ofRows
private theorem box21932_7_gram47_run0_eq : (box21932_7_gram41_right.bind (run row21932Orientation.signs 8 0x9460a264a06486726172607276427042)) = box21932_7_gram47_run0 := by decide +kernel

private theorem box21932_7_gram47_run : box21932_7_gram41_right.bind (run row21932Orientation.signs 8 0x9460a264a06486726172607276427042) = box21932_7_gram47_run0 :=
  box21932_7_gram47_run0_eq

private def box21932_7_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_7_gram47_run0 0 0 1 2 (92165845478062) false).map Grid.toRows)
private def box21932_7_gram47_left : Option (Grid 12) := box21932_7_gram47_leftRows.map Grid.ofRows
private theorem box21932_7_gram47_left_eq : splitChild? row21932Orientation.signs box21932_7_gram47_run0 0 0 1 2 (92165845478062) false = box21932_7_gram47_left := by decide +kernel

private def box21932_7_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_7_gram47_run0 0 0 1 2 (92165845478062) true).map Grid.toRows)
private def box21932_7_gram47_right : Option (Grid 12) := box21932_7_gram47_rightRows.map Grid.ofRows
private theorem box21932_7_gram47_right_eq : splitChild? row21932Orientation.signs box21932_7_gram47_run0 0 0 1 2 (92165845478062) true = box21932_7_gram47_right := by decide +kernel

private def box21932_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram47_left.bind (run row21932Orientation.signs 32 0xa953a382a342a251a94095baa5b9a587a9b5a765a154a054a94095baa5b9a586a086a9b5a05495438532867182719460a9409540a586a08690438132803286718571827165419460a164716490436072614270428532753281324051542173215321432150213210))).map Grid.toRows)
private def box21932_7_gram48_run0 : Option (Grid 12) := box21932_7_gram48_run0Rows.map Grid.ofRows
private theorem box21932_7_gram48_run0_eq : (box21932_7_gram47_left.bind (run row21932Orientation.signs 32 0xa953a382a342a251a94095baa5b9a587a9b5a765a154a054a94095baa5b9a586a086a9b5a05495438532867182719460a9409540a586a08690438132803286718571827165419460a164716490436072614270428532753281324051542173215321432150213210)) = box21932_7_gram48_run0 := by decide +kernel

private def box21932_7_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram48_run0.bind (run row21932Orientation.signs 20 0xa953a382a342a251a94095baa5b9a587a9b5a765a154a054a94095baa5b9a586a086a9b5a0549543))).map Grid.toRows)
private def box21932_7_gram48_run32 : Option (Grid 12) := box21932_7_gram48_run32Rows.map Grid.ofRows
private theorem box21932_7_gram48_run32_eq : (box21932_7_gram48_run0.bind (run row21932Orientation.signs 20 0xa953a382a342a251a94095baa5b9a587a9b5a765a154a054a94095baa5b9a586a086a9b5a0549543)) = box21932_7_gram48_run32 := by decide +kernel

private theorem box21932_7_gram48_run : box21932_7_gram47_left.bind (run row21932Orientation.signs 52 0xa953a382a342a251a94095baa5b9a587a9b5a765a154a054a94095baa5b9a586a086a9b5a05495438532867182719460a9409540a586a08690438132803286718571827165419460a164716490436072614270428532753281324051542173215321432150213210) = box21932_7_gram48_run32 :=
  run_from_eq row21932Orientation.signs 32 20 0xa953a382a342a251a94095baa5b9a587a9b5a765a154a054a94095baa5b9a586a086a9b5a05495438532867182719460a9409540a586a08690438132803286718571827165419460a164716490436072614270428532753281324051542173215321432150213210 box21932_7_gram48_run0_eq (box21932_7_gram48_run32_eq)

def box21932_7_gram48 : Tree 12 := .close 52 0xa953a382a342a251a94095baa5b9a587a9b5a765a154a054a94095baa5b9a586a086a9b5a05495438532867182719460a9409540a586a08690438132803286718571827165419460a164716490436072614270428532753281324051542173215321432150213210
private theorem box21932_7_gram48_checked : box21932_7_gram48.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram47_left = true :=
  Tree.checkToFrom_close_eq box21932_7_gram48_run (by decide +kernel)

private def box21932_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram47_right.bind (run row21932Orientation.signs 32 0x945354215321432194602130321095baa5b9a587a9b5a7849543904360728532753284327032827140519541823185215421732153214321a960946021303210a587a08673858675a784a054a573a743a0439043657260726542a3427042853275328432813282714051853182315421732153214321502121303210))).map Grid.toRows)
private def box21932_7_gram49_run0 : Option (Grid 12) := box21932_7_gram49_run0Rows.map Grid.ofRows
private theorem box21932_7_gram49_run0_eq : (box21932_7_gram47_right.bind (run row21932Orientation.signs 32 0x945354215321432194602130321095baa5b9a587a9b5a7849543904360728532753284327032827140519541823185215421732153214321a960946021303210a587a08673858675a784a054a573a743a0439043657260726542a3427042853275328432813282714051853182315421732153214321502121303210)) = box21932_7_gram49_run0 := by decide +kernel

private def box21932_7_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram49_run0.bind (run row21932Orientation.signs 30 0x945354215321432194602130321095baa5b9a587a9b5a7849543904360728532753284327032827140519541823185215421732153214321a9609460))).map Grid.toRows)
private def box21932_7_gram49_run32 : Option (Grid 12) := box21932_7_gram49_run32Rows.map Grid.ofRows
private theorem box21932_7_gram49_run32_eq : (box21932_7_gram49_run0.bind (run row21932Orientation.signs 30 0x945354215321432194602130321095baa5b9a587a9b5a7849543904360728532753284327032827140519541823185215421732153214321a9609460)) = box21932_7_gram49_run32 := by decide +kernel

private theorem box21932_7_gram49_run : box21932_7_gram47_right.bind (run row21932Orientation.signs 62 0x945354215321432194602130321095baa5b9a587a9b5a7849543904360728532753284327032827140519541823185215421732153214321a960946021303210a587a08673858675a784a054a573a743a0439043657260726542a3427042853275328432813282714051853182315421732153214321502121303210) = box21932_7_gram49_run32 :=
  run_from_eq row21932Orientation.signs 32 30 0x945354215321432194602130321095baa5b9a587a9b5a7849543904360728532753284327032827140519541823185215421732153214321a960946021303210a587a08673858675a784a054a573a743a0439043657260726542a3427042853275328432813282714051853182315421732153214321502121303210 box21932_7_gram49_run0_eq (box21932_7_gram49_run32_eq)

def box21932_7_gram49 : Tree 12 := .close 62 0x945354215321432194602130321095baa5b9a587a9b5a7849543904360728532753284327032827140519541823185215421732153214321a960946021303210a587a08673858675a784a054a573a743a0439043657260726542a3427042853275328432813282714051853182315421732153214321502121303210
private theorem box21932_7_gram49_checked : box21932_7_gram49.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram47_right = true :=
  Tree.checkToFrom_close_eq box21932_7_gram49_run (by decide +kernel)

def box21932_7_gram47 : Tree 12 := .split 8 0x9460a264a06486726172607276427042 1 2 (92165845478062) box21932_7_gram48 box21932_7_gram49
private theorem box21932_7_gram47_checked : box21932_7_gram47.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram41_right = true :=
  Tree.checkToFrom_split_eq box21932_7_gram47_run box21932_7_gram47_left_eq box21932_7_gram47_right_eq box21932_7_gram48_checked box21932_7_gram49_checked

def box21932_7_gram41 : Tree 12 := .split 3 0x543140314321 2 4 (-74428626505822) box21932_7_gram42 box21932_7_gram47
private theorem box21932_7_gram41_checked : box21932_7_gram41.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram35_right = true :=
  Tree.checkToFrom_split_eq box21932_7_gram41_run box21932_7_gram41_left_eq box21932_7_gram41_right_eq box21932_7_gram42_checked box21932_7_gram47_checked

def box21932_7_gram35 : Tree 12 := .split 24 0x803282718132827175328132713270328271823173215321213032108132827121303210213032102130321021303210 2 4 (-85085031512430) box21932_7_gram36 box21932_7_gram41
theorem box21932_7_gram35_checked : box21932_7_gram35.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram15_right = true :=
  Tree.checkToFrom_split_eq box21932_7_gram35_run box21932_7_gram35_left_eq box21932_7_gram35_right_eq box21932_7_gram36_checked box21932_7_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
