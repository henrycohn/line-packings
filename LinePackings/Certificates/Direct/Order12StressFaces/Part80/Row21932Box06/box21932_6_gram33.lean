module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box06.Bounds

/-! # Gram checks for row 21932 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram15_right.bind (run row21932Orientation.signs 24 0x803282717532813270328271823173213210213032108132827182315321502121303210213032102130321021303210))).map Grid.toRows)
private def box21932_6_gram33_run0 : Option (Grid 12) := box21932_6_gram33_run0Rows.map Grid.ofRows
private theorem box21932_6_gram33_run0_eq : (box21932_6_gram15_right.bind (run row21932Orientation.signs 24 0x803282717532813270328271823173213210213032108132827182315321502121303210213032102130321021303210)) = box21932_6_gram33_run0 := by decide +kernel

private theorem box21932_6_gram33_run : box21932_6_gram15_right.bind (run row21932Orientation.signs 24 0x803282717532813270328271823173213210213032108132827182315321502121303210213032102130321021303210) = box21932_6_gram33_run0 :=
  box21932_6_gram33_run0_eq

private def box21932_6_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_6_gram33_run0 0 0 2 4 (-84690924238874) false).map Grid.toRows)
private def box21932_6_gram33_left : Option (Grid 12) := box21932_6_gram33_leftRows.map Grid.ofRows
private theorem box21932_6_gram33_left_eq : splitChild? row21932Orientation.signs box21932_6_gram33_run0 0 0 2 4 (-84690924238874) false = box21932_6_gram33_left := by decide +kernel

private def box21932_6_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_6_gram33_run0 0 0 2 4 (-84690924238874) true).map Grid.toRows)
private def box21932_6_gram33_right : Option (Grid 12) := box21932_6_gram33_rightRows.map Grid.ofRows
private theorem box21932_6_gram33_right_eq : splitChild? row21932Orientation.signs box21932_6_gram33_run0 0 0 2 4 (-84690924238874) true = box21932_6_gram33_right := by decide +kernel

private def box21932_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram33_left.bind (run row21932Orientation.signs 8 0x92109163a74363724372764261424321))).map Grid.toRows)
private def box21932_6_gram34_run0 : Option (Grid 12) := box21932_6_gram34_run0Rows.map Grid.ofRows
private theorem box21932_6_gram34_run0_eq : (box21932_6_gram33_left.bind (run row21932Orientation.signs 8 0x92109163a74363724372764261424321)) = box21932_6_gram34_run0 := by decide +kernel

private theorem box21932_6_gram34_run : box21932_6_gram33_left.bind (run row21932Orientation.signs 8 0x92109163a74363724372764261424321) = box21932_6_gram34_run0 :=
  box21932_6_gram34_run0_eq

private def box21932_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_6_gram34_run0 0 0 2 4 (-95462060264357) false).map Grid.toRows)
private def box21932_6_gram34_left : Option (Grid 12) := box21932_6_gram34_leftRows.map Grid.ofRows
private theorem box21932_6_gram34_left_eq : splitChild? row21932Orientation.signs box21932_6_gram34_run0 0 0 2 4 (-95462060264357) false = box21932_6_gram34_left := by decide +kernel

private def box21932_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_6_gram34_run0 0 0 2 4 (-95462060264357) true).map Grid.toRows)
private def box21932_6_gram34_right : Option (Grid 12) := box21932_6_gram34_rightRows.map Grid.ofRows
private theorem box21932_6_gram34_right_eq : splitChild? row21932Orientation.signs box21932_6_gram34_run0 0 0 2 4 (-95462060264357) true = box21932_6_gram34_right := by decide +kernel

private def box21932_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram34_left.bind (run row21932Orientation.signs 32 0xa096a9b5a054a532549095baa5b9a9b5a674a274a753a253a53295baa5b9a9b5a25395baa5b9a9b5a96095baa5b9a086a9b58693957397629871a960921095baa086a9b58693957391639762a5329871867195716190a960976094609210a086869391639762a342a0427042987140316190976092609210a674a2749163a743a243867263724372617260729762764261427042403154214321))).map Grid.toRows)
private def box21932_6_gram35_run0 : Option (Grid 12) := box21932_6_gram35_run0Rows.map Grid.ofRows
private theorem box21932_6_gram35_run0_eq : (box21932_6_gram34_left.bind (run row21932Orientation.signs 32 0xa096a9b5a054a532549095baa5b9a9b5a674a274a753a253a53295baa5b9a9b5a25395baa5b9a9b5a96095baa5b9a086a9b58693957397629871a960921095baa086a9b58693957391639762a5329871867195716190a960976094609210a086869391639762a342a0427042987140316190976092609210a674a2749163a743a243867263724372617260729762764261427042403154214321)) = box21932_6_gram35_run0 := by decide +kernel

private def box21932_6_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram35_run0.bind (run row21932Orientation.signs 32 0xa096a9b5a054a532549095baa5b9a9b5a674a274a753a253a53295baa5b9a9b5a25395baa5b9a9b5a96095baa5b9a086a9b58693957397629871a960921095baa086a9b58693957391639762a5329871867195716190a9609760))).map Grid.toRows)
private def box21932_6_gram35_run32 : Option (Grid 12) := box21932_6_gram35_run32Rows.map Grid.ofRows
private theorem box21932_6_gram35_run32_eq : (box21932_6_gram35_run0.bind (run row21932Orientation.signs 32 0xa096a9b5a054a532549095baa5b9a9b5a674a274a753a253a53295baa5b9a9b5a25395baa5b9a9b5a96095baa5b9a086a9b58693957397629871a960921095baa086a9b58693957391639762a5329871867195716190a9609760)) = box21932_6_gram35_run32 := by decide +kernel

private def box21932_6_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram35_run32.bind (run row21932Orientation.signs 13 0xa096a9b5a054a532549095baa5b9a9b5a674a274a753a253a532))).map Grid.toRows)
private def box21932_6_gram35_run64 : Option (Grid 12) := box21932_6_gram35_run64Rows.map Grid.ofRows
private theorem box21932_6_gram35_run64_eq : (box21932_6_gram35_run32.bind (run row21932Orientation.signs 13 0xa096a9b5a054a532549095baa5b9a9b5a674a274a753a253a532)) = box21932_6_gram35_run64 := by decide +kernel

private theorem box21932_6_gram35_run : box21932_6_gram34_left.bind (run row21932Orientation.signs 77 0xa096a9b5a054a532549095baa5b9a9b5a674a274a753a253a53295baa5b9a9b5a25395baa5b9a9b5a96095baa5b9a086a9b58693957397629871a960921095baa086a9b58693957391639762a5329871867195716190a960976094609210a086869391639762a342a0427042987140316190976092609210a674a2749163a743a243867263724372617260729762764261427042403154214321) = box21932_6_gram35_run64 :=
  run_from_eq row21932Orientation.signs 32 45 0xa096a9b5a054a532549095baa5b9a9b5a674a274a753a253a53295baa5b9a9b5a25395baa5b9a9b5a96095baa5b9a086a9b58693957397629871a960921095baa086a9b58693957391639762a5329871867195716190a960976094609210a086869391639762a342a0427042987140316190976092609210a674a2749163a743a243867263724372617260729762764261427042403154214321 box21932_6_gram35_run0_eq (run_from_eq row21932Orientation.signs 32 13 0xa096a9b5a054a532549095baa5b9a9b5a674a274a753a253a53295baa5b9a9b5a25395baa5b9a9b5a96095baa5b9a086a9b58693957397629871a960921095baa086a9b58693957391639762a5329871867195716190a9609760 box21932_6_gram35_run32_eq (box21932_6_gram35_run64_eq))

def box21932_6_gram35 : Tree 12 := .close 77 0xa096a9b5a054a532549095baa5b9a9b5a674a274a753a253a53295baa5b9a9b5a25395baa5b9a9b5a96095baa5b9a086a9b58693957397629871a960921095baa086a9b58693957391639762a5329871867195716190a960976094609210a086869391639762a342a0427042987140316190976092609210a674a2749163a743a243867263724372617260729762764261427042403154214321
private theorem box21932_6_gram35_checked : box21932_6_gram35.checkToFrom row21932Orientation.signs (fun _ => false) box21932_6_gram34_left = true :=
  Tree.checkToFrom_close_eq box21932_6_gram35_run (by decide +kernel)

private def box21932_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram34_right.bind (run row21932Orientation.signs 22 0x987197629240a0428671976094609260a2749163867263726172607297627642714261427042543240314321))).map Grid.toRows)
private def box21932_6_gram36_run0 : Option (Grid 12) := box21932_6_gram36_run0Rows.map Grid.ofRows
private theorem box21932_6_gram36_run0_eq : (box21932_6_gram34_right.bind (run row21932Orientation.signs 22 0x987197629240a0428671976094609260a2749163867263726172607297627642714261427042543240314321)) = box21932_6_gram36_run0 := by decide +kernel

private theorem box21932_6_gram36_run : box21932_6_gram34_right.bind (run row21932Orientation.signs 22 0x987197629240a0428671976094609260a2749163867263726172607297627642714261427042543240314321) = box21932_6_gram36_run0 :=
  box21932_6_gram36_run0_eq

private def box21932_6_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_6_gram36_run0 0 0 1 2 (91416088391995) false).map Grid.toRows)
private def box21932_6_gram36_left : Option (Grid 12) := box21932_6_gram36_leftRows.map Grid.ofRows
private theorem box21932_6_gram36_left_eq : splitChild? row21932Orientation.signs box21932_6_gram36_run0 0 0 1 2 (91416088391995) false = box21932_6_gram36_left := by decide +kernel

private def box21932_6_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_6_gram36_run0 0 0 1 2 (91416088391995) true).map Grid.toRows)
private def box21932_6_gram36_right : Option (Grid 12) := box21932_6_gram36_rightRows.map Grid.ofRows
private theorem box21932_6_gram36_right_eq : splitChild? row21932Orientation.signs box21932_6_gram36_run0 0 0 1 2 (91416088391995) true = box21932_6_gram36_right := by decide +kernel

private def box21932_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram36_left.bind (run row21932Orientation.signs 32 0xa950a54095baa5b9a587a096a9b5a674a054a753a53285328271a960a24095baa5b9a9b5a054a53281328271a96095baa5b9a9b5a0549543a342a042a53275328132957182719761a9609460a086a674a274716486939163a743a2436372a342734261427532803282314031542173215321432150213210))).map Grid.toRows)
private def box21932_6_gram37_run0 : Option (Grid 12) := box21932_6_gram37_run0Rows.map Grid.ofRows
private theorem box21932_6_gram37_run0_eq : (box21932_6_gram36_left.bind (run row21932Orientation.signs 32 0xa950a54095baa5b9a587a096a9b5a674a054a753a53285328271a960a24095baa5b9a9b5a054a53281328271a96095baa5b9a9b5a0549543a342a042a53275328132957182719761a9609460a086a674a274716486939163a743a2436372a342734261427532803282314031542173215321432150213210)) = box21932_6_gram37_run0 := by decide +kernel

private def box21932_6_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram37_run0.bind (run row21932Orientation.signs 28 0xa950a54095baa5b9a587a096a9b5a674a054a753a53285328271a960a24095baa5b9a9b5a054a53281328271a96095baa5b9a9b5a0549543))).map Grid.toRows)
private def box21932_6_gram37_run32 : Option (Grid 12) := box21932_6_gram37_run32Rows.map Grid.ofRows
private theorem box21932_6_gram37_run32_eq : (box21932_6_gram37_run0.bind (run row21932Orientation.signs 28 0xa950a54095baa5b9a587a096a9b5a674a054a753a53285328271a960a24095baa5b9a9b5a054a53281328271a96095baa5b9a9b5a0549543)) = box21932_6_gram37_run32 := by decide +kernel

private theorem box21932_6_gram37_run : box21932_6_gram36_left.bind (run row21932Orientation.signs 60 0xa950a54095baa5b9a587a096a9b5a674a054a753a53285328271a960a24095baa5b9a9b5a054a53281328271a96095baa5b9a9b5a0549543a342a042a53275328132957182719761a9609460a086a674a274716486939163a743a2436372a342734261427532803282314031542173215321432150213210) = box21932_6_gram37_run32 :=
  run_from_eq row21932Orientation.signs 32 28 0xa950a54095baa5b9a587a096a9b5a674a054a753a53285328271a960a24095baa5b9a9b5a054a53281328271a96095baa5b9a9b5a0549543a342a042a53275328132957182719761a9609460a086a674a274716486939163a743a2436372a342734261427532803282314031542173215321432150213210 box21932_6_gram37_run0_eq (box21932_6_gram37_run32_eq)

def box21932_6_gram37 : Tree 12 := .close 60 0xa950a54095baa5b9a587a096a9b5a674a054a753a53285328271a960a24095baa5b9a9b5a054a53281328271a96095baa5b9a9b5a0549543a342a042a53275328132957182719761a9609460a086a674a274716486939163a743a2436372a342734261427532803282314031542173215321432150213210
private theorem box21932_6_gram37_checked : box21932_6_gram37.checkToFrom row21932Orientation.signs (fun _ => false) box21932_6_gram36_left = true :=
  Tree.checkToFrom_close_eq box21932_6_gram37_run (by decide +kernel)

private def box21932_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram36_right.bind (run row21932Orientation.signs 32 0xa5b9a9b595739762a5327532976173215321a960213092103210a674a274a054a5739163a743a243a0436372a342714261425421732143215021402121303210))).map Grid.toRows)
private def box21932_6_gram38_run0 : Option (Grid 12) := box21932_6_gram38_run0Rows.map Grid.ofRows
private theorem box21932_6_gram38_run0_eq : (box21932_6_gram36_right.bind (run row21932Orientation.signs 32 0xa5b9a9b595739762a5327532976173215321a960213092103210a674a274a054a5739163a743a243a0436372a342714261425421732143215021402121303210)) = box21932_6_gram38_run0 := by decide +kernel

private theorem box21932_6_gram38_run : box21932_6_gram36_right.bind (run row21932Orientation.signs 32 0xa5b9a9b595739762a5327532976173215321a960213092103210a674a274a054a5739163a743a243a0436372a342714261425421732143215021402121303210) = box21932_6_gram38_run0 :=
  box21932_6_gram38_run0_eq

def box21932_6_gram38 : Tree 12 := .close 32 0xa5b9a9b595739762a5327532976173215321a960213092103210a674a274a054a5739163a743a243a0436372a342714261425421732143215021402121303210
private theorem box21932_6_gram38_checked : box21932_6_gram38.checkToFrom row21932Orientation.signs (fun _ => false) box21932_6_gram36_right = true :=
  Tree.checkToFrom_close_eq box21932_6_gram38_run (by decide +kernel)

def box21932_6_gram36 : Tree 12 := .split 22 0x987197629240a0428671976094609260a2749163867263726172607297627642714261427042543240314321 1 2 (91416088391995) box21932_6_gram37 box21932_6_gram38
private theorem box21932_6_gram36_checked : box21932_6_gram36.checkToFrom row21932Orientation.signs (fun _ => false) box21932_6_gram34_right = true :=
  Tree.checkToFrom_split_eq box21932_6_gram36_run box21932_6_gram36_left_eq box21932_6_gram36_right_eq box21932_6_gram37_checked box21932_6_gram38_checked

def box21932_6_gram34 : Tree 12 := .split 8 0x92109163a74363724372764261424321 2 4 (-95462060264357) box21932_6_gram35 box21932_6_gram36
private theorem box21932_6_gram34_checked : box21932_6_gram34.checkToFrom row21932Orientation.signs (fun _ => false) box21932_6_gram33_left = true :=
  Tree.checkToFrom_split_eq box21932_6_gram34_run box21932_6_gram34_left_eq box21932_6_gram34_right_eq box21932_6_gram35_checked box21932_6_gram36_checked

private def box21932_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram33_right.bind (run row21932Orientation.signs 2 0x54324321))).map Grid.toRows)
private def box21932_6_gram39_run0 : Option (Grid 12) := box21932_6_gram39_run0Rows.map Grid.ofRows
private theorem box21932_6_gram39_run0_eq : (box21932_6_gram33_right.bind (run row21932Orientation.signs 2 0x54324321)) = box21932_6_gram39_run0 := by decide +kernel

private theorem box21932_6_gram39_run : box21932_6_gram33_right.bind (run row21932Orientation.signs 2 0x54324321) = box21932_6_gram39_run0 :=
  box21932_6_gram39_run0_eq

private def box21932_6_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_6_gram39_run0 0 0 2 4 (-73919788213392) false).map Grid.toRows)
private def box21932_6_gram39_left : Option (Grid 12) := box21932_6_gram39_leftRows.map Grid.ofRows
private theorem box21932_6_gram39_left_eq : splitChild? row21932Orientation.signs box21932_6_gram39_run0 0 0 2 4 (-73919788213392) false = box21932_6_gram39_left := by decide +kernel

private def box21932_6_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_6_gram39_run0 0 0 2 4 (-73919788213392) true).map Grid.toRows)
private def box21932_6_gram39_right : Option (Grid 12) := box21932_6_gram39_rightRows.map Grid.ofRows
private theorem box21932_6_gram39_right_eq : splitChild? row21932Orientation.signs box21932_6_gram39_run0 0 0 2 4 (-73919788213392) true = box21932_6_gram39_right := by decide +kernel

private def box21932_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram39_left.bind (run row21932Orientation.signs 6 0x9460a2746172607276427142))).map Grid.toRows)
private def box21932_6_gram40_run0 : Option (Grid 12) := box21932_6_gram40_run0Rows.map Grid.ofRows
private theorem box21932_6_gram40_run0_eq : (box21932_6_gram39_left.bind (run row21932Orientation.signs 6 0x9460a2746172607276427142)) = box21932_6_gram40_run0 := by decide +kernel

private theorem box21932_6_gram40_run : box21932_6_gram39_left.bind (run row21932Orientation.signs 6 0x9460a2746172607276427142) = box21932_6_gram40_run0 :=
  box21932_6_gram40_run0_eq

private def box21932_6_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_6_gram40_run0 0 0 1 2 (91416088391995) false).map Grid.toRows)
private def box21932_6_gram40_left : Option (Grid 12) := box21932_6_gram40_leftRows.map Grid.ofRows
private theorem box21932_6_gram40_left_eq : splitChild? row21932Orientation.signs box21932_6_gram40_run0 0 0 1 2 (91416088391995) false = box21932_6_gram40_left := by decide +kernel

private def box21932_6_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_6_gram40_run0 0 0 1 2 (91416088391995) true).map Grid.toRows)
private def box21932_6_gram40_right : Option (Grid 12) := box21932_6_gram40_rightRows.map Grid.ofRows
private theorem box21932_6_gram40_right_eq : splitChild? row21932Orientation.signs box21932_6_gram40_run0 0 0 1 2 (91416088391995) true = box21932_6_gram40_right := by decide +kernel

private def box21932_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram40_left.bind (run row21932Orientation.signs 32 0x95baa5b9a587a9b5a753a96095baa5b9a587a9b5a054a732a960a24095baa5b9a9b5a054a960a5b9a587a086a9b5853286718271a960a05495438132827194609510a587a0869043a342a0428532753281328032867182719460a274a743867260727342714261427042813282714051542173215321432150213210))).map Grid.toRows)
private def box21932_6_gram41_run0 : Option (Grid 12) := box21932_6_gram41_run0Rows.map Grid.ofRows
private theorem box21932_6_gram41_run0_eq : (box21932_6_gram40_left.bind (run row21932Orientation.signs 32 0x95baa5b9a587a9b5a753a96095baa5b9a587a9b5a054a732a960a24095baa5b9a9b5a054a960a5b9a587a086a9b5853286718271a960a05495438132827194609510a587a0869043a342a0428532753281328032867182719460a274a743867260727342714261427042813282714051542173215321432150213210)) = box21932_6_gram41_run0 := by decide +kernel

private def box21932_6_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram41_run0.bind (run row21932Orientation.signs 30 0x95baa5b9a587a9b5a753a96095baa5b9a587a9b5a054a732a960a24095baa5b9a9b5a054a960a5b9a587a086a9b5853286718271a960a05495438132))).map Grid.toRows)
private def box21932_6_gram41_run32 : Option (Grid 12) := box21932_6_gram41_run32Rows.map Grid.ofRows
private theorem box21932_6_gram41_run32_eq : (box21932_6_gram41_run0.bind (run row21932Orientation.signs 30 0x95baa5b9a587a9b5a753a96095baa5b9a587a9b5a054a732a960a24095baa5b9a9b5a054a960a5b9a587a086a9b5853286718271a960a05495438132)) = box21932_6_gram41_run32 := by decide +kernel

private theorem box21932_6_gram41_run : box21932_6_gram40_left.bind (run row21932Orientation.signs 62 0x95baa5b9a587a9b5a753a96095baa5b9a587a9b5a054a732a960a24095baa5b9a9b5a054a960a5b9a587a086a9b5853286718271a960a05495438132827194609510a587a0869043a342a0428532753281328032867182719460a274a743867260727342714261427042813282714051542173215321432150213210) = box21932_6_gram41_run32 :=
  run_from_eq row21932Orientation.signs 32 30 0x95baa5b9a587a9b5a753a96095baa5b9a587a9b5a054a732a960a24095baa5b9a9b5a054a960a5b9a587a086a9b5853286718271a960a05495438132827194609510a587a0869043a342a0428532753281328032867182719460a274a743867260727342714261427042813282714051542173215321432150213210 box21932_6_gram41_run0_eq (box21932_6_gram41_run32_eq)

def box21932_6_gram41 : Tree 12 := .close 62 0x95baa5b9a587a9b5a753a96095baa5b9a587a9b5a054a732a960a24095baa5b9a9b5a054a960a5b9a587a086a9b5853286718271a960a05495438132827194609510a587a0869043a342a0428532753281328032867182719460a274a743867260727342714261427042813282714051542173215321432150213210
private theorem box21932_6_gram41_checked : box21932_6_gram41.checkToFrom row21932Orientation.signs (fun _ => false) box21932_6_gram40_left = true :=
  Tree.checkToFrom_close_eq box21932_6_gram41_run (by decide +kernel)

private def box21932_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram40_right.bind (run row21932Orientation.signs 32 0x6593653295baa5b9a587a9b5a78495739543637297627342853275328432857182715421732153214321a9609460924021303210a587a0868675a784a054a5739243a0438672657260726542a3427142704285327532843281328032703282714051853182315421732153214321502121303210))).map Grid.toRows)
private def box21932_6_gram42_run0 : Option (Grid 12) := box21932_6_gram42_run0Rows.map Grid.ofRows
private theorem box21932_6_gram42_run0_eq : (box21932_6_gram40_right.bind (run row21932Orientation.signs 32 0x6593653295baa5b9a587a9b5a78495739543637297627342853275328432857182715421732153214321a9609460924021303210a587a0868675a784a054a5739243a0438672657260726542a3427142704285327532843281328032703282714051853182315421732153214321502121303210)) = box21932_6_gram42_run0 := by decide +kernel

private def box21932_6_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram42_run0.bind (run row21932Orientation.signs 26 0x6593653295baa5b9a587a9b5a78495739543637297627342853275328432857182715421732153214321a9609460924021303210))).map Grid.toRows)
private def box21932_6_gram42_run32 : Option (Grid 12) := box21932_6_gram42_run32Rows.map Grid.ofRows
private theorem box21932_6_gram42_run32_eq : (box21932_6_gram42_run0.bind (run row21932Orientation.signs 26 0x6593653295baa5b9a587a9b5a78495739543637297627342853275328432857182715421732153214321a9609460924021303210)) = box21932_6_gram42_run32 := by decide +kernel

private theorem box21932_6_gram42_run : box21932_6_gram40_right.bind (run row21932Orientation.signs 58 0x6593653295baa5b9a587a9b5a78495739543637297627342853275328432857182715421732153214321a9609460924021303210a587a0868675a784a054a5739243a0438672657260726542a3427142704285327532843281328032703282714051853182315421732153214321502121303210) = box21932_6_gram42_run32 :=
  run_from_eq row21932Orientation.signs 32 26 0x6593653295baa5b9a587a9b5a78495739543637297627342853275328432857182715421732153214321a9609460924021303210a587a0868675a784a054a5739243a0438672657260726542a3427142704285327532843281328032703282714051853182315421732153214321502121303210 box21932_6_gram42_run0_eq (box21932_6_gram42_run32_eq)

def box21932_6_gram42 : Tree 12 := .close 58 0x6593653295baa5b9a587a9b5a78495739543637297627342853275328432857182715421732153214321a9609460924021303210a587a0868675a784a054a5739243a0438672657260726542a3427142704285327532843281328032703282714051853182315421732153214321502121303210
private theorem box21932_6_gram42_checked : box21932_6_gram42.checkToFrom row21932Orientation.signs (fun _ => false) box21932_6_gram40_right = true :=
  Tree.checkToFrom_close_eq box21932_6_gram42_run (by decide +kernel)

def box21932_6_gram40 : Tree 12 := .split 6 0x9460a2746172607276427142 1 2 (91416088391995) box21932_6_gram41 box21932_6_gram42
private theorem box21932_6_gram40_checked : box21932_6_gram40.checkToFrom row21932Orientation.signs (fun _ => false) box21932_6_gram39_left = true :=
  Tree.checkToFrom_split_eq box21932_6_gram40_run box21932_6_gram40_left_eq box21932_6_gram40_right_eq box21932_6_gram41_checked box21932_6_gram42_checked

private def box21932_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram39_right.bind (run row21932Orientation.signs 17 0x813282719460716490436142a0429460a26461726072764271427042405154214321))).map Grid.toRows)
private def box21932_6_gram43_run0 : Option (Grid 12) := box21932_6_gram43_run0Rows.map Grid.ofRows
private theorem box21932_6_gram43_run0_eq : (box21932_6_gram39_right.bind (run row21932Orientation.signs 17 0x813282719460716490436142a0429460a26461726072764271427042405154214321)) = box21932_6_gram43_run0 := by decide +kernel

private theorem box21932_6_gram43_run : box21932_6_gram39_right.bind (run row21932Orientation.signs 17 0x813282719460716490436142a0429460a26461726072764271427042405154214321) = box21932_6_gram43_run0 :=
  box21932_6_gram43_run0_eq

private def box21932_6_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_6_gram43_run0 0 0 1 2 (91416088391995) false).map Grid.toRows)
private def box21932_6_gram43_left : Option (Grid 12) := box21932_6_gram43_leftRows.map Grid.ofRows
private theorem box21932_6_gram43_left_eq : splitChild? row21932Orientation.signs box21932_6_gram43_run0 0 0 1 2 (91416088391995) false = box21932_6_gram43_left := by decide +kernel

private def box21932_6_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_6_gram43_run0 0 0 1 2 (91416088391995) true).map Grid.toRows)
private def box21932_6_gram43_right : Option (Grid 12) := box21932_6_gram43_rightRows.map Grid.ofRows
private theorem box21932_6_gram43_right_eq : splitChild? row21932Orientation.signs box21932_6_gram43_run0 0 0 1 2 (91416088391995) true = box21932_6_gram43_right := by decide +kernel

private def box21932_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram43_left.bind (run row21932Orientation.signs 32 0xa096a9b5a05495baa5b9a586a9b595438532a9409540a586a08680328671857182716541946086747164904360726142704275328432813282714051542173215321432150213210))).map Grid.toRows)
private def box21932_6_gram44_run0 : Option (Grid 12) := box21932_6_gram44_run0Rows.map Grid.ofRows
private theorem box21932_6_gram44_run0_eq : (box21932_6_gram43_left.bind (run row21932Orientation.signs 32 0xa096a9b5a05495baa5b9a586a9b595438532a9409540a586a08680328671857182716541946086747164904360726142704275328432813282714051542173215321432150213210)) = box21932_6_gram44_run0 := by decide +kernel

private def box21932_6_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram44_run0.bind (run row21932Orientation.signs 4 0xa096a9b5a05495ba))).map Grid.toRows)
private def box21932_6_gram44_run32 : Option (Grid 12) := box21932_6_gram44_run32Rows.map Grid.ofRows
private theorem box21932_6_gram44_run32_eq : (box21932_6_gram44_run0.bind (run row21932Orientation.signs 4 0xa096a9b5a05495ba)) = box21932_6_gram44_run32 := by decide +kernel

private theorem box21932_6_gram44_run : box21932_6_gram43_left.bind (run row21932Orientation.signs 36 0xa096a9b5a05495baa5b9a586a9b595438532a9409540a586a08680328671857182716541946086747164904360726142704275328432813282714051542173215321432150213210) = box21932_6_gram44_run32 :=
  run_from_eq row21932Orientation.signs 32 4 0xa096a9b5a05495baa5b9a586a9b595438532a9409540a586a08680328671857182716541946086747164904360726142704275328432813282714051542173215321432150213210 box21932_6_gram44_run0_eq (box21932_6_gram44_run32_eq)

def box21932_6_gram44 : Tree 12 := .close 36 0xa096a9b5a05495baa5b9a586a9b595438532a9409540a586a08680328671857182716541946086747164904360726142704275328432813282714051542173215321432150213210
private theorem box21932_6_gram44_checked : box21932_6_gram44.checkToFrom row21932Orientation.signs (fun _ => false) box21932_6_gram43_left = true :=
  Tree.checkToFrom_close_eq box21932_6_gram44_run (by decide +kernel)

private def box21932_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram43_right.bind (run row21932Orientation.signs 32 0x659363726532732153212130321095baa5b9a587a9b5a78495436372853275328432857182719541823154217321532143219460a940a54021303210a586a086867580739043867265726072654273427142704285327532813282714051853182315421732153214321502121303210))).map Grid.toRows)
private def box21932_6_gram45_run0 : Option (Grid 12) := box21932_6_gram45_run0Rows.map Grid.ofRows
private theorem box21932_6_gram45_run0_eq : (box21932_6_gram43_right.bind (run row21932Orientation.signs 32 0x659363726532732153212130321095baa5b9a587a9b5a78495436372853275328432857182719541823154217321532143219460a940a54021303210a586a086867580739043867265726072654273427142704285327532813282714051853182315421732153214321502121303210)) = box21932_6_gram45_run0 := by decide +kernel

private def box21932_6_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram45_run0.bind (run row21932Orientation.signs 24 0x659363726532732153212130321095baa5b9a587a9b5a784954363728532753284328571827195418231542173215321))).map Grid.toRows)
private def box21932_6_gram45_run32 : Option (Grid 12) := box21932_6_gram45_run32Rows.map Grid.ofRows
private theorem box21932_6_gram45_run32_eq : (box21932_6_gram45_run0.bind (run row21932Orientation.signs 24 0x659363726532732153212130321095baa5b9a587a9b5a784954363728532753284328571827195418231542173215321)) = box21932_6_gram45_run32 := by decide +kernel

private theorem box21932_6_gram45_run : box21932_6_gram43_right.bind (run row21932Orientation.signs 56 0x659363726532732153212130321095baa5b9a587a9b5a78495436372853275328432857182719541823154217321532143219460a940a54021303210a586a086867580739043867265726072654273427142704285327532813282714051853182315421732153214321502121303210) = box21932_6_gram45_run32 :=
  run_from_eq row21932Orientation.signs 32 24 0x659363726532732153212130321095baa5b9a587a9b5a78495436372853275328432857182719541823154217321532143219460a940a54021303210a586a086867580739043867265726072654273427142704285327532813282714051853182315421732153214321502121303210 box21932_6_gram45_run0_eq (box21932_6_gram45_run32_eq)

def box21932_6_gram45 : Tree 12 := .close 56 0x659363726532732153212130321095baa5b9a587a9b5a78495436372853275328432857182719541823154217321532143219460a940a54021303210a586a086867580739043867265726072654273427142704285327532813282714051853182315421732153214321502121303210
private theorem box21932_6_gram45_checked : box21932_6_gram45.checkToFrom row21932Orientation.signs (fun _ => false) box21932_6_gram43_right = true :=
  Tree.checkToFrom_close_eq box21932_6_gram45_run (by decide +kernel)

def box21932_6_gram43 : Tree 12 := .split 17 0x813282719460716490436142a0429460a26461726072764271427042405154214321 1 2 (91416088391995) box21932_6_gram44 box21932_6_gram45
private theorem box21932_6_gram43_checked : box21932_6_gram43.checkToFrom row21932Orientation.signs (fun _ => false) box21932_6_gram39_right = true :=
  Tree.checkToFrom_split_eq box21932_6_gram43_run box21932_6_gram43_left_eq box21932_6_gram43_right_eq box21932_6_gram44_checked box21932_6_gram45_checked

def box21932_6_gram39 : Tree 12 := .split 2 0x54324321 2 4 (-73919788213392) box21932_6_gram40 box21932_6_gram43
private theorem box21932_6_gram39_checked : box21932_6_gram39.checkToFrom row21932Orientation.signs (fun _ => false) box21932_6_gram33_right = true :=
  Tree.checkToFrom_split_eq box21932_6_gram39_run box21932_6_gram39_left_eq box21932_6_gram39_right_eq box21932_6_gram40_checked box21932_6_gram43_checked

def box21932_6_gram33 : Tree 12 := .split 24 0x803282717532813270328271823173213210213032108132827182315321502121303210213032102130321021303210 2 4 (-84690924238874) box21932_6_gram34 box21932_6_gram39
theorem box21932_6_gram33_checked : box21932_6_gram33.checkToFrom row21932Orientation.signs (fun _ => false) box21932_6_gram15_right = true :=
  Tree.checkToFrom_split_eq box21932_6_gram33_run box21932_6_gram33_left_eq box21932_6_gram33_right_eq box21932_6_gram34_checked box21932_6_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
