module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box10.Bounds

/-! # Gram checks for row 21932 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram15_right.bind (run row21932Orientation.signs 27 0x537173215021213032107532813271327032827182317321213032108132827121303210813282718231213032102130321021303210))).map Grid.toRows)
private def box21932_10_gram37_run0 : Option (Grid 12) := box21932_10_gram37_run0Rows.map Grid.ofRows
private theorem box21932_10_gram37_run0_eq : (box21932_10_gram15_right.bind (run row21932Orientation.signs 27 0x537173215021213032107532813271327032827182317321213032108132827121303210813282718231213032102130321021303210)) = box21932_10_gram37_run0 := by decide +kernel

private theorem box21932_10_gram37_run : box21932_10_gram15_right.bind (run row21932Orientation.signs 27 0x537173215021213032107532813271327032827182317321213032108132827121303210813282718231213032102130321021303210) = box21932_10_gram37_run0 :=
  box21932_10_gram37_run0_eq

private def box21932_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram37_run0 0 0 2 4 (-86068902480379) false).map Grid.toRows)
private def box21932_10_gram37_left : Option (Grid 12) := box21932_10_gram37_leftRows.map Grid.ofRows
private theorem box21932_10_gram37_left_eq : splitChild? row21932Orientation.signs box21932_10_gram37_run0 0 0 2 4 (-86068902480379) false = box21932_10_gram37_left := by decide +kernel

private def box21932_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram37_run0 0 0 2 4 (-86068902480379) true).map Grid.toRows)
private def box21932_10_gram37_right : Option (Grid 12) := box21932_10_gram37_rightRows.map Grid.ofRows
private theorem box21932_10_gram37_right_eq : splitChild? row21932Orientation.signs box21932_10_gram37_run0 0 0 2 4 (-86068902480379) true = box21932_10_gram37_right := by decide +kernel

private def box21932_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram37_left.bind (run row21932Orientation.signs 6 0xa274a7434372803282714321))).map Grid.toRows)
private def box21932_10_gram38_run0 : Option (Grid 12) := box21932_10_gram38_run0Rows.map Grid.ofRows
private theorem box21932_10_gram38_run0_eq : (box21932_10_gram37_left.bind (run row21932Orientation.signs 6 0xa274a7434372803282714321)) = box21932_10_gram38_run0 := by decide +kernel

private theorem box21932_10_gram38_run : box21932_10_gram37_left.bind (run row21932Orientation.signs 6 0xa274a7434372803282714321) = box21932_10_gram38_run0 :=
  box21932_10_gram38_run0_eq

private def box21932_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram38_run0 0 0 2 4 (-96346099749734) false).map Grid.toRows)
private def box21932_10_gram38_left : Option (Grid 12) := box21932_10_gram38_leftRows.map Grid.ofRows
private theorem box21932_10_gram38_left_eq : splitChild? row21932Orientation.signs box21932_10_gram38_run0 0 0 2 4 (-96346099749734) false = box21932_10_gram38_left := by decide +kernel

private def box21932_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram38_run0 0 0 2 4 (-96346099749734) true).map Grid.toRows)
private def box21932_10_gram38_right : Option (Grid 12) := box21932_10_gram38_rightRows.map Grid.ofRows
private theorem box21932_10_gram38_right_eq : splitChild? row21932Orientation.signs box21932_10_gram38_run0 0 0 2 4 (-96346099749734) true = box21932_10_gram38_right := by decide +kernel

private def box21932_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram38_left.bind (run row21932Orientation.signs 32 0x63a9a9b595baa5b9a9b59573a960976095baa5b9a086a9b58693957397627042a532987153714031a9609760921095baa086a9b571a4869395739163a24343a297627042a532a132987140316190a960921095baa086a9b571a4869395739163a24343a29762a342a142a532a132987195716190a9609760926091609210a086a674a27497649163a743a243867263724372617260727642a3426142a042704240314321))).map Grid.toRows)
private def box21932_10_gram39_run0 : Option (Grid 12) := box21932_10_gram39_run0Rows.map Grid.ofRows
private theorem box21932_10_gram39_run0_eq : (box21932_10_gram38_left.bind (run row21932Orientation.signs 32 0x63a9a9b595baa5b9a9b59573a960976095baa5b9a086a9b58693957397627042a532987153714031a9609760921095baa086a9b571a4869395739163a24343a297627042a532a132987140316190a960921095baa086a9b571a4869395739163a24343a29762a342a142a532a132987195716190a9609760926091609210a086a674a27497649163a743a243867263724372617260727642a3426142a042704240314321)) = box21932_10_gram39_run0 := by decide +kernel

private def box21932_10_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram39_run0.bind (run row21932Orientation.signs 32 0x63a9a9b595baa5b9a9b59573a960976095baa5b9a086a9b58693957397627042a532987153714031a9609760921095baa086a9b571a4869395739163a24343a297627042a532a132987140316190a960921095baa086a9b571a4869395739163a24343a2))).map Grid.toRows)
private def box21932_10_gram39_run32 : Option (Grid 12) := box21932_10_gram39_run32Rows.map Grid.ofRows
private theorem box21932_10_gram39_run32_eq : (box21932_10_gram39_run0.bind (run row21932Orientation.signs 32 0x63a9a9b595baa5b9a9b59573a960976095baa5b9a086a9b58693957397627042a532987153714031a9609760921095baa086a9b571a4869395739163a24343a297627042a532a132987140316190a960921095baa086a9b571a4869395739163a24343a2)) = box21932_10_gram39_run32 := by decide +kernel

private def box21932_10_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram39_run32.bind (run row21932Orientation.signs 18 0x63a9a9b595baa5b9a9b59573a960976095baa5b9a086a9b58693957397627042a5329871))).map Grid.toRows)
private def box21932_10_gram39_run64 : Option (Grid 12) := box21932_10_gram39_run64Rows.map Grid.ofRows
private theorem box21932_10_gram39_run64_eq : (box21932_10_gram39_run32.bind (run row21932Orientation.signs 18 0x63a9a9b595baa5b9a9b59573a960976095baa5b9a086a9b58693957397627042a5329871)) = box21932_10_gram39_run64 := by decide +kernel

private theorem box21932_10_gram39_run : box21932_10_gram38_left.bind (run row21932Orientation.signs 82 0x63a9a9b595baa5b9a9b59573a960976095baa5b9a086a9b58693957397627042a532987153714031a9609760921095baa086a9b571a4869395739163a24343a297627042a532a132987140316190a960921095baa086a9b571a4869395739163a24343a29762a342a142a532a132987195716190a9609760926091609210a086a674a27497649163a743a243867263724372617260727642a3426142a042704240314321) = box21932_10_gram39_run64 :=
  run_from_eq row21932Orientation.signs 32 50 0x63a9a9b595baa5b9a9b59573a960976095baa5b9a086a9b58693957397627042a532987153714031a9609760921095baa086a9b571a4869395739163a24343a297627042a532a132987140316190a960921095baa086a9b571a4869395739163a24343a29762a342a142a532a132987195716190a9609760926091609210a086a674a27497649163a743a243867263724372617260727642a3426142a042704240314321 box21932_10_gram39_run0_eq (run_from_eq row21932Orientation.signs 32 18 0x63a9a9b595baa5b9a9b59573a960976095baa5b9a086a9b58693957397627042a532987153714031a9609760921095baa086a9b571a4869395739163a24343a297627042a532a132987140316190a960921095baa086a9b571a4869395739163a24343a2 box21932_10_gram39_run32_eq (box21932_10_gram39_run64_eq))

def box21932_10_gram39 : Tree 12 := .close 82 0x63a9a9b595baa5b9a9b59573a960976095baa5b9a086a9b58693957397627042a532987153714031a9609760921095baa086a9b571a4869395739163a24343a297627042a532a132987140316190a960921095baa086a9b571a4869395739163a24343a29762a342a142a532a132987195716190a9609760926091609210a086a674a27497649163a743a243867263724372617260727642a3426142a042704240314321
private theorem box21932_10_gram39_checked : box21932_10_gram39.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram38_left = true :=
  Tree.checkToFrom_close_eq box21932_10_gram39_run (by decide +kernel)

private def box21932_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram38_right.bind (run row21932Orientation.signs 7 0x60727642a0427042543240319240))).map Grid.toRows)
private def box21932_10_gram40_run0 : Option (Grid 12) := box21932_10_gram40_run0Rows.map Grid.ofRows
private theorem box21932_10_gram40_run0_eq : (box21932_10_gram38_right.bind (run row21932Orientation.signs 7 0x60727642a0427042543240319240)) = box21932_10_gram40_run0 := by decide +kernel

private theorem box21932_10_gram40_run : box21932_10_gram38_right.bind (run row21932Orientation.signs 7 0x60727642a0427042543240319240) = box21932_10_gram40_run0 :=
  box21932_10_gram40_run0_eq

private def box21932_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram40_run0 0 0 1 2 (94436543765619) false).map Grid.toRows)
private def box21932_10_gram40_left : Option (Grid 12) := box21932_10_gram40_leftRows.map Grid.ofRows
private theorem box21932_10_gram40_left_eq : splitChild? row21932Orientation.signs box21932_10_gram40_run0 0 0 1 2 (94436543765619) false = box21932_10_gram40_left := by decide +kernel

private def box21932_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram40_run0 0 0 1 2 (94436543765619) true).map Grid.toRows)
private def box21932_10_gram40_right : Option (Grid 12) := box21932_10_gram40_rightRows.map Grid.ofRows
private theorem box21932_10_gram40_right_eq : splitChild? row21932Orientation.signs box21932_10_gram40_run0 0 0 1 2 (94436543765619) true = box21932_10_gram40_right := by decide +kernel

private def box21932_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram40_left.bind (run row21932Orientation.signs 32 0xa960a0868672803286718271a53281328271813282719761a674a274916386729762a3426142a042a73281329460a274a743a24363726172a342714275328231403173215321432150213210))).map Grid.toRows)
private def box21932_10_gram41_run0 : Option (Grid 12) := box21932_10_gram41_run0Rows.map Grid.ofRows
private theorem box21932_10_gram41_run0_eq : (box21932_10_gram40_left.bind (run row21932Orientation.signs 32 0xa960a0868672803286718271a53281328271813282719761a674a274916386729762a3426142a042a73281329460a274a743a24363726172a342714275328231403173215321432150213210)) = box21932_10_gram41_run0 := by decide +kernel

private def box21932_10_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram41_run0.bind (run row21932Orientation.signs 6 0xa960a0868672803286718271))).map Grid.toRows)
private def box21932_10_gram41_run32 : Option (Grid 12) := box21932_10_gram41_run32Rows.map Grid.ofRows
private theorem box21932_10_gram41_run32_eq : (box21932_10_gram41_run0.bind (run row21932Orientation.signs 6 0xa960a0868672803286718271)) = box21932_10_gram41_run32 := by decide +kernel

private theorem box21932_10_gram41_run : box21932_10_gram40_left.bind (run row21932Orientation.signs 38 0xa960a0868672803286718271a53281328271813282719761a674a274916386729762a3426142a042a73281329460a274a743a24363726172a342714275328231403173215321432150213210) = box21932_10_gram41_run32 :=
  run_from_eq row21932Orientation.signs 32 6 0xa960a0868672803286718271a53281328271813282719761a674a274916386729762a3426142a042a73281329460a274a743a24363726172a342714275328231403173215321432150213210 box21932_10_gram41_run0_eq (box21932_10_gram41_run32_eq)

private def box21932_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram41_run32 0 0 2 4 (-91207501115057) false).map Grid.toRows)
private def box21932_10_gram41_left : Option (Grid 12) := box21932_10_gram41_leftRows.map Grid.ofRows
private theorem box21932_10_gram41_left_eq : splitChild? row21932Orientation.signs box21932_10_gram41_run32 0 0 2 4 (-91207501115057) false = box21932_10_gram41_left := by decide +kernel

private def box21932_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram41_run32 0 0 2 4 (-91207501115057) true).map Grid.toRows)
private def box21932_10_gram41_right : Option (Grid 12) := box21932_10_gram41_rightRows.map Grid.ofRows
private theorem box21932_10_gram41_right_eq : splitChild? row21932Orientation.signs box21932_10_gram41_run32 0 0 2 4 (-91207501115057) true = box21932_10_gram41_right := by decide +kernel

private def box21932_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram41_left.bind (run row21932Orientation.signs 22 0x945395baa5b9a9b59573a53295719761a9609460a086a674a27460727642a342734271426142403154214321))).map Grid.toRows)
private def box21932_10_gram42_run0 : Option (Grid 12) := box21932_10_gram42_run0Rows.map Grid.ofRows
private theorem box21932_10_gram42_run0_eq : (box21932_10_gram41_left.bind (run row21932Orientation.signs 22 0x945395baa5b9a9b59573a53295719761a9609460a086a674a27460727642a342734271426142403154214321)) = box21932_10_gram42_run0 := by decide +kernel

private theorem box21932_10_gram42_run : box21932_10_gram41_left.bind (run row21932Orientation.signs 22 0x945395baa5b9a9b59573a53295719761a9609460a086a674a27460727642a342734271426142403154214321) = box21932_10_gram42_run0 :=
  box21932_10_gram42_run0_eq

def box21932_10_gram42 : Tree 12 := .close 22 0x945395baa5b9a9b59573a53295719761a9609460a086a674a27460727642a342734271426142403154214321
private theorem box21932_10_gram42_checked : box21932_10_gram42.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram41_left = true :=
  Tree.checkToFrom_close_eq box21932_10_gram42_run (by decide +kernel)

private def box21932_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram41_right.bind (run row21932Orientation.signs 32 0xa096a9b5a054a53295baa5b9a9b59573a342a53295719761a960a5b9a086a9b5a674a2747164957391639543a2438672637260727642a342734261427042403154214321))).map Grid.toRows)
private def box21932_10_gram43_run0 : Option (Grid 12) := box21932_10_gram43_run0Rows.map Grid.ofRows
private theorem box21932_10_gram43_run0_eq : (box21932_10_gram41_right.bind (run row21932Orientation.signs 32 0xa096a9b5a054a53295baa5b9a9b59573a342a53295719761a960a5b9a086a9b5a674a2747164957391639543a2438672637260727642a342734261427042403154214321)) = box21932_10_gram43_run0 := by decide +kernel

private def box21932_10_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram43_run0.bind (run row21932Orientation.signs 2 0xa096a9b5))).map Grid.toRows)
private def box21932_10_gram43_run32 : Option (Grid 12) := box21932_10_gram43_run32Rows.map Grid.ofRows
private theorem box21932_10_gram43_run32_eq : (box21932_10_gram43_run0.bind (run row21932Orientation.signs 2 0xa096a9b5)) = box21932_10_gram43_run32 := by decide +kernel

private theorem box21932_10_gram43_run : box21932_10_gram41_right.bind (run row21932Orientation.signs 34 0xa096a9b5a054a53295baa5b9a9b59573a342a53295719761a960a5b9a086a9b5a674a2747164957391639543a2438672637260727642a342734261427042403154214321) = box21932_10_gram43_run32 :=
  run_from_eq row21932Orientation.signs 32 2 0xa096a9b5a054a53295baa5b9a9b59573a342a53295719761a960a5b9a086a9b5a674a2747164957391639543a2438672637260727642a342734261427042403154214321 box21932_10_gram43_run0_eq (box21932_10_gram43_run32_eq)

def box21932_10_gram43 : Tree 12 := .close 34 0xa096a9b5a054a53295baa5b9a9b59573a342a53295719761a960a5b9a086a9b5a674a2747164957391639543a2438672637260727642a342734261427042403154214321
private theorem box21932_10_gram43_checked : box21932_10_gram43.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram41_right = true :=
  Tree.checkToFrom_close_eq box21932_10_gram43_run (by decide +kernel)

def box21932_10_gram41 : Tree 12 := .split 38 0xa960a0868672803286718271a53281328271813282719761a674a274916386729762a3426142a042a73281329460a274a743a24363726172a342714275328231403173215321432150213210 2 4 (-91207501115057) box21932_10_gram42 box21932_10_gram43
private theorem box21932_10_gram41_checked : box21932_10_gram41.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram40_left = true :=
  Tree.checkToFrom_split_eq box21932_10_gram41_run box21932_10_gram41_left_eq box21932_10_gram41_right_eq box21932_10_gram42_checked box21932_10_gram43_checked

private def box21932_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram40_right.bind (run row21932Orientation.signs 32 0x95baa5b9a9b59573a5327532976173215321a9603210a086a674a2749163a743a24386726372617260729762a342614271328032703282717321432121303210))).map Grid.toRows)
private def box21932_10_gram44_run0 : Option (Grid 12) := box21932_10_gram44_run0Rows.map Grid.ofRows
private theorem box21932_10_gram44_run0_eq : (box21932_10_gram40_right.bind (run row21932Orientation.signs 32 0x95baa5b9a9b59573a5327532976173215321a9603210a086a674a2749163a743a24386726372617260729762a342614271328032703282717321432121303210)) = box21932_10_gram44_run0 := by decide +kernel

private theorem box21932_10_gram44_run : box21932_10_gram40_right.bind (run row21932Orientation.signs 32 0x95baa5b9a9b59573a5327532976173215321a9603210a086a674a2749163a743a24386726372617260729762a342614271328032703282717321432121303210) = box21932_10_gram44_run0 :=
  box21932_10_gram44_run0_eq

def box21932_10_gram44 : Tree 12 := .close 32 0x95baa5b9a9b59573a5327532976173215321a9603210a086a674a2749163a743a24386726372617260729762a342614271328032703282717321432121303210
private theorem box21932_10_gram44_checked : box21932_10_gram44.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram40_right = true :=
  Tree.checkToFrom_close_eq box21932_10_gram44_run (by decide +kernel)

def box21932_10_gram40 : Tree 12 := .split 7 0x60727642a0427042543240319240 1 2 (94436543765619) box21932_10_gram41 box21932_10_gram44
private theorem box21932_10_gram40_checked : box21932_10_gram40.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram38_right = true :=
  Tree.checkToFrom_split_eq box21932_10_gram40_run box21932_10_gram40_left_eq box21932_10_gram40_right_eq box21932_10_gram41_checked box21932_10_gram44_checked

def box21932_10_gram38 : Tree 12 := .split 6 0xa274a7434372803282714321 2 4 (-96346099749734) box21932_10_gram39 box21932_10_gram40
private theorem box21932_10_gram38_checked : box21932_10_gram38.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram37_left = true :=
  Tree.checkToFrom_split_eq box21932_10_gram38_run box21932_10_gram38_left_eq box21932_10_gram38_right_eq box21932_10_gram39_checked box21932_10_gram40_checked

private def box21932_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram37_right.bind (run row21932Orientation.signs 4 0x5432813282714321))).map Grid.toRows)
private def box21932_10_gram45_run0 : Option (Grid 12) := box21932_10_gram45_run0Rows.map Grid.ofRows
private theorem box21932_10_gram45_run0_eq : (box21932_10_gram37_right.bind (run row21932Orientation.signs 4 0x5432813282714321)) = box21932_10_gram45_run0 := by decide +kernel

private theorem box21932_10_gram45_run : box21932_10_gram37_right.bind (run row21932Orientation.signs 4 0x5432813282714321) = box21932_10_gram45_run0 :=
  box21932_10_gram45_run0_eq

private def box21932_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram45_run0 0 0 2 4 (-75791705211024) false).map Grid.toRows)
private def box21932_10_gram45_left : Option (Grid 12) := box21932_10_gram45_leftRows.map Grid.ofRows
private theorem box21932_10_gram45_left_eq : splitChild? row21932Orientation.signs box21932_10_gram45_run0 0 0 2 4 (-75791705211024) false = box21932_10_gram45_left := by decide +kernel

private def box21932_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram45_run0 0 0 2 4 (-75791705211024) true).map Grid.toRows)
private def box21932_10_gram45_right : Option (Grid 12) := box21932_10_gram45_rightRows.map Grid.ofRows
private theorem box21932_10_gram45_right_eq : splitChild? row21932Orientation.signs box21932_10_gram45_run0 0 0 2 4 (-75791705211024) true = box21932_10_gram45_right := by decide +kernel

private def box21932_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram45_left.bind (run row21932Orientation.signs 5 0x97646172607276427142))).map Grid.toRows)
private def box21932_10_gram46_run0 : Option (Grid 12) := box21932_10_gram46_run0Rows.map Grid.ofRows
private theorem box21932_10_gram46_run0_eq : (box21932_10_gram45_left.bind (run row21932Orientation.signs 5 0x97646172607276427142)) = box21932_10_gram46_run0 := by decide +kernel

private theorem box21932_10_gram46_run : box21932_10_gram45_left.bind (run row21932Orientation.signs 5 0x97646172607276427142) = box21932_10_gram46_run0 :=
  box21932_10_gram46_run0_eq

private def box21932_10_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram46_run0 0 0 1 2 (94436543765619) false).map Grid.toRows)
private def box21932_10_gram46_left : Option (Grid 12) := box21932_10_gram46_leftRows.map Grid.ofRows
private theorem box21932_10_gram46_left_eq : splitChild? row21932Orientation.signs box21932_10_gram46_run0 0 0 1 2 (94436543765619) false = box21932_10_gram46_left := by decide +kernel

private def box21932_10_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram46_run0 0 0 1 2 (94436543765619) true).map Grid.toRows)
private def box21932_10_gram46_right : Option (Grid 12) := box21932_10_gram46_rightRows.map Grid.ofRows
private theorem box21932_10_gram46_right_eq : splitChild? row21932Orientation.signs box21932_10_gram46_run0 0 0 1 2 (94436543765619) true = box21932_10_gram46_right := by decide +kernel

private def box21932_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram46_left.bind (run row21932Orientation.signs 24 0x853280328271a587a086a784867284328132803282718132857182719460714275328132732153214321502140213210))).map Grid.toRows)
private def box21932_10_gram47_run0 : Option (Grid 12) := box21932_10_gram47_run0Rows.map Grid.ofRows
private theorem box21932_10_gram47_run0_eq : (box21932_10_gram46_left.bind (run row21932Orientation.signs 24 0x853280328271a587a086a784867284328132803282718132857182719460714275328132732153214321502140213210)) = box21932_10_gram47_run0 := by decide +kernel

private theorem box21932_10_gram47_run : box21932_10_gram46_left.bind (run row21932Orientation.signs 24 0x853280328271a587a086a784867284328132803282718132857182719460714275328132732153214321502140213210) = box21932_10_gram47_run0 :=
  box21932_10_gram47_run0_eq

private def box21932_10_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram47_run0 0 0 2 4 (-80930303845702) false).map Grid.toRows)
private def box21932_10_gram47_left : Option (Grid 12) := box21932_10_gram47_leftRows.map Grid.ofRows
private theorem box21932_10_gram47_left_eq : splitChild? row21932Orientation.signs box21932_10_gram47_run0 0 0 2 4 (-80930303845702) false = box21932_10_gram47_left := by decide +kernel

private def box21932_10_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram47_run0 0 0 2 4 (-80930303845702) true).map Grid.toRows)
private def box21932_10_gram47_right : Option (Grid 12) := box21932_10_gram47_rightRows.map Grid.ofRows
private theorem box21932_10_gram47_right_eq : splitChild? row21932Orientation.signs box21932_10_gram47_run0 0 0 2 4 (-80930303845702) true = box21932_10_gram47_right := by decide +kernel

private def box21932_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram47_left.bind (run row21932Orientation.signs 32 0xa096a9b5a674a054a532a25195baa5b9a587a9b5a274a1549543a3428571a960946095baa5b9a587a086a9b5a784a67495439043a142a042753284328132803286719571857182719761a9609460a587a086a784a674a274a0549163a7439043867263726072764273427142614270428432403154214321))).map Grid.toRows)
private def box21932_10_gram48_run0 : Option (Grid 12) := box21932_10_gram48_run0Rows.map Grid.ofRows
private theorem box21932_10_gram48_run0_eq : (box21932_10_gram47_left.bind (run row21932Orientation.signs 32 0xa096a9b5a674a054a532a25195baa5b9a587a9b5a274a1549543a3428571a960946095baa5b9a587a086a9b5a784a67495439043a142a042753284328132803286719571857182719761a9609460a587a086a784a674a274a0549163a7439043867263726072764273427142614270428432403154214321)) = box21932_10_gram48_run0 := by decide +kernel

private def box21932_10_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram48_run0.bind (run row21932Orientation.signs 28 0xa096a9b5a674a054a532a25195baa5b9a587a9b5a274a1549543a3428571a960946095baa5b9a587a086a9b5a784a67495439043a142a042))).map Grid.toRows)
private def box21932_10_gram48_run32 : Option (Grid 12) := box21932_10_gram48_run32Rows.map Grid.ofRows
private theorem box21932_10_gram48_run32_eq : (box21932_10_gram48_run0.bind (run row21932Orientation.signs 28 0xa096a9b5a674a054a532a25195baa5b9a587a9b5a274a1549543a3428571a960946095baa5b9a587a086a9b5a784a67495439043a142a042)) = box21932_10_gram48_run32 := by decide +kernel

private theorem box21932_10_gram48_run : box21932_10_gram47_left.bind (run row21932Orientation.signs 60 0xa096a9b5a674a054a532a25195baa5b9a587a9b5a274a1549543a3428571a960946095baa5b9a587a086a9b5a784a67495439043a142a042753284328132803286719571857182719761a9609460a587a086a784a674a274a0549163a7439043867263726072764273427142614270428432403154214321) = box21932_10_gram48_run32 :=
  run_from_eq row21932Orientation.signs 32 28 0xa096a9b5a674a054a532a25195baa5b9a587a9b5a274a1549543a3428571a960946095baa5b9a587a086a9b5a784a67495439043a142a042753284328132803286719571857182719761a9609460a587a086a784a674a274a0549163a7439043867263726072764273427142614270428432403154214321 box21932_10_gram48_run0_eq (box21932_10_gram48_run32_eq)

def box21932_10_gram48 : Tree 12 := .close 60 0xa096a9b5a674a054a532a25195baa5b9a587a9b5a274a1549543a3428571a960946095baa5b9a587a086a9b5a784a67495439043a142a042753284328132803286719571857182719761a9609460a587a086a784a674a274a0549163a7439043867263726072764273427142614270428432403154214321
private theorem box21932_10_gram48_checked : box21932_10_gram48.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram47_left = true :=
  Tree.checkToFrom_close_eq box21932_10_gram48_run (by decide +kernel)

private def box21932_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram47_right.bind (run row21932Orientation.signs 32 0xa6b5b6a5b695659395baa5b9a587a9b58571a94095baa5b9a086a9b5a674a05495439460a9409510a5b9a587a086a9b5a78495439043657275328432867185718271a96094609510a587a0868675a784a0549043637260727642654273427142614270428432405154214321))).map Grid.toRows)
private def box21932_10_gram49_run0 : Option (Grid 12) := box21932_10_gram49_run0Rows.map Grid.ofRows
private theorem box21932_10_gram49_run0_eq : (box21932_10_gram47_right.bind (run row21932Orientation.signs 32 0xa6b5b6a5b695659395baa5b9a587a9b58571a94095baa5b9a086a9b5a674a05495439460a9409510a5b9a587a086a9b5a78495439043657275328432867185718271a96094609510a587a0868675a784a0549043637260727642654273427142614270428432405154214321)) = box21932_10_gram49_run0 := by decide +kernel

private def box21932_10_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram49_run0.bind (run row21932Orientation.signs 22 0xa6b5b6a5b695659395baa5b9a587a9b58571a94095baa5b9a086a9b5a674a05495439460a9409510a5b9a587))).map Grid.toRows)
private def box21932_10_gram49_run32 : Option (Grid 12) := box21932_10_gram49_run32Rows.map Grid.ofRows
private theorem box21932_10_gram49_run32_eq : (box21932_10_gram49_run0.bind (run row21932Orientation.signs 22 0xa6b5b6a5b695659395baa5b9a587a9b58571a94095baa5b9a086a9b5a674a05495439460a9409510a5b9a587)) = box21932_10_gram49_run32 := by decide +kernel

private theorem box21932_10_gram49_run : box21932_10_gram47_right.bind (run row21932Orientation.signs 54 0xa6b5b6a5b695659395baa5b9a587a9b58571a94095baa5b9a086a9b5a674a05495439460a9409510a5b9a587a086a9b5a78495439043657275328432867185718271a96094609510a587a0868675a784a0549043637260727642654273427142614270428432405154214321) = box21932_10_gram49_run32 :=
  run_from_eq row21932Orientation.signs 32 22 0xa6b5b6a5b695659395baa5b9a587a9b58571a94095baa5b9a086a9b5a674a05495439460a9409510a5b9a587a086a9b5a78495439043657275328432867185718271a96094609510a587a0868675a784a0549043637260727642654273427142614270428432405154214321 box21932_10_gram49_run0_eq (box21932_10_gram49_run32_eq)

def box21932_10_gram49 : Tree 12 := .close 54 0xa6b5b6a5b695659395baa5b9a587a9b58571a94095baa5b9a086a9b5a674a05495439460a9409510a5b9a587a086a9b5a78495439043657275328432867185718271a96094609510a587a0868675a784a0549043637260727642654273427142614270428432405154214321
private theorem box21932_10_gram49_checked : box21932_10_gram49.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram47_right = true :=
  Tree.checkToFrom_close_eq box21932_10_gram49_run (by decide +kernel)

def box21932_10_gram47 : Tree 12 := .split 24 0x853280328271a587a086a784867284328132803282718132857182719460714275328132732153214321502140213210 2 4 (-80930303845702) box21932_10_gram48 box21932_10_gram49
private theorem box21932_10_gram47_checked : box21932_10_gram47.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram46_left = true :=
  Tree.checkToFrom_split_eq box21932_10_gram47_run box21932_10_gram47_left_eq box21932_10_gram47_right_eq box21932_10_gram48_checked box21932_10_gram49_checked

private def box21932_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram46_right.bind (run row21932Orientation.signs 32 0xa6b5b69565939573975363726542653297615421732153212130321095baa5b9a587a9b5738595737532713285719761852173215321a9602130321095baa5b9a587a086a9b573859573807391638672637260727142614270428532753281327032827197614051823185215421732153215021a96021303210a587a0867385a054a573827380739163a743867263726072a342714261427042853275328132703282714051853182315421732153214321502121303210))).map Grid.toRows)
private def box21932_10_gram50_run0 : Option (Grid 12) := box21932_10_gram50_run0Rows.map Grid.ofRows
private theorem box21932_10_gram50_run0_eq : (box21932_10_gram46_right.bind (run row21932Orientation.signs 32 0xa6b5b69565939573975363726542653297615421732153212130321095baa5b9a587a9b5738595737532713285719761852173215321a9602130321095baa5b9a587a086a9b573859573807391638672637260727142614270428532753281327032827197614051823185215421732153215021a96021303210a587a0867385a054a573827380739163a743867263726072a342714261427042853275328132703282714051853182315421732153214321502121303210)) = box21932_10_gram50_run0 := by decide +kernel

private def box21932_10_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram50_run0.bind (run row21932Orientation.signs 32 0xa6b5b69565939573975363726542653297615421732153212130321095baa5b9a587a9b5738595737532713285719761852173215321a9602130321095baa5b9a587a086a9b573859573807391638672637260727142614270428532753281327032827197614051823185215421732153215021a9602130))).map Grid.toRows)
private def box21932_10_gram50_run32 : Option (Grid 12) := box21932_10_gram50_run32Rows.map Grid.ofRows
private theorem box21932_10_gram50_run32_eq : (box21932_10_gram50_run0.bind (run row21932Orientation.signs 32 0xa6b5b69565939573975363726542653297615421732153212130321095baa5b9a587a9b5738595737532713285719761852173215321a9602130321095baa5b9a587a086a9b573859573807391638672637260727142614270428532753281327032827197614051823185215421732153215021a9602130)) = box21932_10_gram50_run32 := by decide +kernel

private def box21932_10_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram50_run32.bind (run row21932Orientation.signs 28 0xa6b5b69565939573975363726542653297615421732153212130321095baa5b9a587a9b5738595737532713285719761852173215321a960))).map Grid.toRows)
private def box21932_10_gram50_run64 : Option (Grid 12) := box21932_10_gram50_run64Rows.map Grid.ofRows
private theorem box21932_10_gram50_run64_eq : (box21932_10_gram50_run32.bind (run row21932Orientation.signs 28 0xa6b5b69565939573975363726542653297615421732153212130321095baa5b9a587a9b5738595737532713285719761852173215321a960)) = box21932_10_gram50_run64 := by decide +kernel

private theorem box21932_10_gram50_run : box21932_10_gram46_right.bind (run row21932Orientation.signs 92 0xa6b5b69565939573975363726542653297615421732153212130321095baa5b9a587a9b5738595737532713285719761852173215321a9602130321095baa5b9a587a086a9b573859573807391638672637260727142614270428532753281327032827197614051823185215421732153215021a96021303210a587a0867385a054a573827380739163a743867263726072a342714261427042853275328132703282714051853182315421732153214321502121303210) = box21932_10_gram50_run64 :=
  run_from_eq row21932Orientation.signs 32 60 0xa6b5b69565939573975363726542653297615421732153212130321095baa5b9a587a9b5738595737532713285719761852173215321a9602130321095baa5b9a587a086a9b573859573807391638672637260727142614270428532753281327032827197614051823185215421732153215021a96021303210a587a0867385a054a573827380739163a743867263726072a342714261427042853275328132703282714051853182315421732153214321502121303210 box21932_10_gram50_run0_eq (run_from_eq row21932Orientation.signs 32 28 0xa6b5b69565939573975363726542653297615421732153212130321095baa5b9a587a9b5738595737532713285719761852173215321a9602130321095baa5b9a587a086a9b573859573807391638672637260727142614270428532753281327032827197614051823185215421732153215021a9602130 box21932_10_gram50_run32_eq (box21932_10_gram50_run64_eq))

def box21932_10_gram50 : Tree 12 := .close 92 0xa6b5b69565939573975363726542653297615421732153212130321095baa5b9a587a9b5738595737532713285719761852173215321a9602130321095baa5b9a587a086a9b573859573807391638672637260727142614270428532753281327032827197614051823185215421732153215021a96021303210a587a0867385a054a573827380739163a743867263726072a342714261427042853275328132703282714051853182315421732153214321502121303210
private theorem box21932_10_gram50_checked : box21932_10_gram50.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram46_right = true :=
  Tree.checkToFrom_close_eq box21932_10_gram50_run (by decide +kernel)

def box21932_10_gram46 : Tree 12 := .split 5 0x97646172607276427142 1 2 (94436543765619) box21932_10_gram47 box21932_10_gram50
private theorem box21932_10_gram46_checked : box21932_10_gram46.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram45_left = true :=
  Tree.checkToFrom_split_eq box21932_10_gram46_run box21932_10_gram46_left_eq box21932_10_gram46_right_eq box21932_10_gram47_checked box21932_10_gram50_checked

private def box21932_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram45_right.bind (run row21932Orientation.signs 8 0x9460a264617260727642704240515421))).map Grid.toRows)
private def box21932_10_gram51_run0 : Option (Grid 12) := box21932_10_gram51_run0Rows.map Grid.ofRows
private theorem box21932_10_gram51_run0_eq : (box21932_10_gram45_right.bind (run row21932Orientation.signs 8 0x9460a264617260727642704240515421)) = box21932_10_gram51_run0 := by decide +kernel

private theorem box21932_10_gram51_run : box21932_10_gram45_right.bind (run row21932Orientation.signs 8 0x9460a264617260727642704240515421) = box21932_10_gram51_run0 :=
  box21932_10_gram51_run0_eq

private def box21932_10_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram51_run0 0 0 1 2 (94436543765619) false).map Grid.toRows)
private def box21932_10_gram51_left : Option (Grid 12) := box21932_10_gram51_leftRows.map Grid.ofRows
private theorem box21932_10_gram51_left_eq : splitChild? row21932Orientation.signs box21932_10_gram51_run0 0 0 1 2 (94436543765619) false = box21932_10_gram51_left := by decide +kernel

private def box21932_10_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram51_run0 0 0 1 2 (94436543765619) true).map Grid.toRows)
private def box21932_10_gram51_right : Option (Grid 12) := box21932_10_gram51_rightRows.map Grid.ofRows
private theorem box21932_10_gram51_right_eq : splitChild? row21932Orientation.signs box21932_10_gram51_run0 0 0 1 2 (94436543765619) true = box21932_10_gram51_right := by decide +kernel

private def box21932_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram51_left.bind (run row21932Orientation.signs 32 0xa940a587a0868532813286718271a784a05484328132857182719460a587a086a78484939043753284328132803285718271986094607164904386726072734261427042813280324051542173215321432150213210))).map Grid.toRows)
private def box21932_10_gram52_run0 : Option (Grid 12) := box21932_10_gram52_run0Rows.map Grid.ofRows
private theorem box21932_10_gram52_run0_eq : (box21932_10_gram51_left.bind (run row21932Orientation.signs 32 0xa940a587a0868532813286718271a784a05484328132857182719460a587a086a78484939043753284328132803285718271986094607164904386726072734261427042813280324051542173215321432150213210)) = box21932_10_gram52_run0 := by decide +kernel

private def box21932_10_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram52_run0.bind (run row21932Orientation.signs 11 0xa940a587a0868532813286718271a784a05484328132))).map Grid.toRows)
private def box21932_10_gram52_run32 : Option (Grid 12) := box21932_10_gram52_run32Rows.map Grid.ofRows
private theorem box21932_10_gram52_run32_eq : (box21932_10_gram52_run0.bind (run row21932Orientation.signs 11 0xa940a587a0868532813286718271a784a05484328132)) = box21932_10_gram52_run32 := by decide +kernel

private theorem box21932_10_gram52_run : box21932_10_gram51_left.bind (run row21932Orientation.signs 43 0xa940a587a0868532813286718271a784a05484328132857182719460a587a086a78484939043753284328132803285718271986094607164904386726072734261427042813280324051542173215321432150213210) = box21932_10_gram52_run32 :=
  run_from_eq row21932Orientation.signs 32 11 0xa940a587a0868532813286718271a784a05484328132857182719460a587a086a78484939043753284328132803285718271986094607164904386726072734261427042813280324051542173215321432150213210 box21932_10_gram52_run0_eq (box21932_10_gram52_run32_eq)

private def box21932_10_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram52_run32 0 0 2 4 (-70653106576347) false).map Grid.toRows)
private def box21932_10_gram52_left : Option (Grid 12) := box21932_10_gram52_leftRows.map Grid.ofRows
private theorem box21932_10_gram52_left_eq : splitChild? row21932Orientation.signs box21932_10_gram52_run32 0 0 2 4 (-70653106576347) false = box21932_10_gram52_left := by decide +kernel

private def box21932_10_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram52_run32 0 0 2 4 (-70653106576347) true).map Grid.toRows)
private def box21932_10_gram52_right : Option (Grid 12) := box21932_10_gram52_rightRows.map Grid.ofRows
private theorem box21932_10_gram52_right_eq : splitChild? row21932Orientation.signs box21932_10_gram52_run32 0 0 2 4 (-70653106576347) true = box21932_10_gram52_right := by decide +kernel

private def box21932_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram52_left.bind (run row21932Orientation.signs 32 0x956465935493945395baa5b9a587a9b5a78495438432857182719460a94095baa5b9a587a086a9b5a784a0548493954390437532843281328671857182719460a940a5b9a587a086a9b58675a784a054849395439043637260727642654273427142614270428432405154214321))).map Grid.toRows)
private def box21932_10_gram53_run0 : Option (Grid 12) := box21932_10_gram53_run0Rows.map Grid.ofRows
private theorem box21932_10_gram53_run0_eq : (box21932_10_gram52_left.bind (run row21932Orientation.signs 32 0x956465935493945395baa5b9a587a9b5a78495438432857182719460a94095baa5b9a587a086a9b5a784a0548493954390437532843281328671857182719460a940a5b9a587a086a9b58675a784a054849395439043637260727642654273427142614270428432405154214321)) = box21932_10_gram53_run0 := by decide +kernel

private def box21932_10_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram53_run0.bind (run row21932Orientation.signs 23 0x956465935493945395baa5b9a587a9b5a78495438432857182719460a94095baa5b9a587a086a9b5a784a0548493))).map Grid.toRows)
private def box21932_10_gram53_run32 : Option (Grid 12) := box21932_10_gram53_run32Rows.map Grid.ofRows
private theorem box21932_10_gram53_run32_eq : (box21932_10_gram53_run0.bind (run row21932Orientation.signs 23 0x956465935493945395baa5b9a587a9b5a78495438432857182719460a94095baa5b9a587a086a9b5a784a0548493)) = box21932_10_gram53_run32 := by decide +kernel

private theorem box21932_10_gram53_run : box21932_10_gram52_left.bind (run row21932Orientation.signs 55 0x956465935493945395baa5b9a587a9b5a78495438432857182719460a94095baa5b9a587a086a9b5a784a0548493954390437532843281328671857182719460a940a5b9a587a086a9b58675a784a054849395439043637260727642654273427142614270428432405154214321) = box21932_10_gram53_run32 :=
  run_from_eq row21932Orientation.signs 32 23 0x956465935493945395baa5b9a587a9b5a78495438432857182719460a94095baa5b9a587a086a9b5a784a0548493954390437532843281328671857182719460a940a5b9a587a086a9b58675a784a054849395439043637260727642654273427142614270428432405154214321 box21932_10_gram53_run0_eq (box21932_10_gram53_run32_eq)

def box21932_10_gram53 : Tree 12 := .close 55 0x956465935493945395baa5b9a587a9b5a78495438432857182719460a94095baa5b9a587a086a9b5a784a0548493954390437532843281328671857182719460a940a5b9a587a086a9b58675a784a054849395439043637260727642654273427142614270428432405154214321
private theorem box21932_10_gram53_checked : box21932_10_gram53.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram52_left = true :=
  Tree.checkToFrom_close_eq box21932_10_gram53_run (by decide +kernel)

private def box21932_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram52_right.bind (run row21932Orientation.signs 32 0xa9b5a94095baa5b9a586a086a9b5a05495438671857154214321a5609460a940a5b9a0864276a9b586757164a0549543904360727642654261427042405154214321))).map Grid.toRows)
private def box21932_10_gram54_run0 : Option (Grid 12) := box21932_10_gram54_run0Rows.map Grid.ofRows
private theorem box21932_10_gram54_run0_eq : (box21932_10_gram52_right.bind (run row21932Orientation.signs 32 0xa9b5a94095baa5b9a586a086a9b5a05495438671857154214321a5609460a940a5b9a0864276a9b586757164a0549543904360727642654261427042405154214321)) = box21932_10_gram54_run0 := by decide +kernel

private def box21932_10_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram54_run0.bind (run row21932Orientation.signs 1 0xa9b5))).map Grid.toRows)
private def box21932_10_gram54_run32 : Option (Grid 12) := box21932_10_gram54_run32Rows.map Grid.ofRows
private theorem box21932_10_gram54_run32_eq : (box21932_10_gram54_run0.bind (run row21932Orientation.signs 1 0xa9b5)) = box21932_10_gram54_run32 := by decide +kernel

private theorem box21932_10_gram54_run : box21932_10_gram52_right.bind (run row21932Orientation.signs 33 0xa9b5a94095baa5b9a586a086a9b5a05495438671857154214321a5609460a940a5b9a0864276a9b586757164a0549543904360727642654261427042405154214321) = box21932_10_gram54_run32 :=
  run_from_eq row21932Orientation.signs 32 1 0xa9b5a94095baa5b9a586a086a9b5a05495438671857154214321a5609460a940a5b9a0864276a9b586757164a0549543904360727642654261427042405154214321 box21932_10_gram54_run0_eq (box21932_10_gram54_run32_eq)

def box21932_10_gram54 : Tree 12 := .close 33 0xa9b5a94095baa5b9a586a086a9b5a05495438671857154214321a5609460a940a5b9a0864276a9b586757164a0549543904360727642654261427042405154214321
private theorem box21932_10_gram54_checked : box21932_10_gram54.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram52_right = true :=
  Tree.checkToFrom_close_eq box21932_10_gram54_run (by decide +kernel)

def box21932_10_gram52 : Tree 12 := .split 43 0xa940a587a0868532813286718271a784a05484328132857182719460a587a086a78484939043753284328132803285718271986094607164904386726072734261427042813280324051542173215321432150213210 2 4 (-70653106576347) box21932_10_gram53 box21932_10_gram54
private theorem box21932_10_gram52_checked : box21932_10_gram52.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram51_left = true :=
  Tree.checkToFrom_split_eq box21932_10_gram52_run box21932_10_gram52_left_eq box21932_10_gram52_right_eq box21932_10_gram53_checked box21932_10_gram54_checked

private def box21932_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram51_right.bind (run row21932Orientation.signs 32 0x30a8a396a096a9b5a674a75495739043637260729762976180315421732153219460321095baa5b9a587a9b57385957391639243637297627142614285327532813270328271976182318521732153214321a960924021303210a587a0867385a784a054a573807391639243a0439043867263726072a3427142614270428532753284328132703282714051853182315421732153214321502121303210))).map Grid.toRows)
private def box21932_10_gram55_run0 : Option (Grid 12) := box21932_10_gram55_run0Rows.map Grid.ofRows
private theorem box21932_10_gram55_run0_eq : (box21932_10_gram51_right.bind (run row21932Orientation.signs 32 0x30a8a396a096a9b5a674a75495739043637260729762976180315421732153219460321095baa5b9a587a9b57385957391639243637297627142614285327532813270328271976182318521732153214321a960924021303210a587a0867385a784a054a573807391639243a0439043867263726072a3427142614270428532753284328132703282714051853182315421732153214321502121303210)) = box21932_10_gram55_run0 := by decide +kernel

private def box21932_10_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram55_run0.bind (run row21932Orientation.signs 32 0x30a8a396a096a9b5a674a75495739043637260729762976180315421732153219460321095baa5b9a587a9b57385957391639243637297627142614285327532813270328271976182318521732153214321a960924021303210a587a086))).map Grid.toRows)
private def box21932_10_gram55_run32 : Option (Grid 12) := box21932_10_gram55_run32Rows.map Grid.ofRows
private theorem box21932_10_gram55_run32_eq : (box21932_10_gram55_run0.bind (run row21932Orientation.signs 32 0x30a8a396a096a9b5a674a75495739043637260729762976180315421732153219460321095baa5b9a587a9b57385957391639243637297627142614285327532813270328271976182318521732153214321a960924021303210a587a086)) = box21932_10_gram55_run32 := by decide +kernel

private def box21932_10_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram55_run32.bind (run row21932Orientation.signs 15 0x30a8a396a096a9b5a674a754957390436372607297629761803154217321))).map Grid.toRows)
private def box21932_10_gram55_run64 : Option (Grid 12) := box21932_10_gram55_run64Rows.map Grid.ofRows
private theorem box21932_10_gram55_run64_eq : (box21932_10_gram55_run32.bind (run row21932Orientation.signs 15 0x30a8a396a096a9b5a674a754957390436372607297629761803154217321)) = box21932_10_gram55_run64 := by decide +kernel

private theorem box21932_10_gram55_run : box21932_10_gram51_right.bind (run row21932Orientation.signs 79 0x30a8a396a096a9b5a674a75495739043637260729762976180315421732153219460321095baa5b9a587a9b57385957391639243637297627142614285327532813270328271976182318521732153214321a960924021303210a587a0867385a784a054a573807391639243a0439043867263726072a3427142614270428532753284328132703282714051853182315421732153214321502121303210) = box21932_10_gram55_run64 :=
  run_from_eq row21932Orientation.signs 32 47 0x30a8a396a096a9b5a674a75495739043637260729762976180315421732153219460321095baa5b9a587a9b57385957391639243637297627142614285327532813270328271976182318521732153214321a960924021303210a587a0867385a784a054a573807391639243a0439043867263726072a3427142614270428532753284328132703282714051853182315421732153214321502121303210 box21932_10_gram55_run0_eq (run_from_eq row21932Orientation.signs 32 15 0x30a8a396a096a9b5a674a75495739043637260729762976180315421732153219460321095baa5b9a587a9b57385957391639243637297627142614285327532813270328271976182318521732153214321a960924021303210a587a086 box21932_10_gram55_run32_eq (box21932_10_gram55_run64_eq))

def box21932_10_gram55 : Tree 12 := .close 79 0x30a8a396a096a9b5a674a75495739043637260729762976180315421732153219460321095baa5b9a587a9b57385957391639243637297627142614285327532813270328271976182318521732153214321a960924021303210a587a0867385a784a054a573807391639243a0439043867263726072a3427142614270428532753284328132703282714051853182315421732153214321502121303210
private theorem box21932_10_gram55_checked : box21932_10_gram55.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram51_right = true :=
  Tree.checkToFrom_close_eq box21932_10_gram55_run (by decide +kernel)

def box21932_10_gram51 : Tree 12 := .split 8 0x9460a264617260727642704240515421 1 2 (94436543765619) box21932_10_gram52 box21932_10_gram55
private theorem box21932_10_gram51_checked : box21932_10_gram51.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram45_right = true :=
  Tree.checkToFrom_split_eq box21932_10_gram51_run box21932_10_gram51_left_eq box21932_10_gram51_right_eq box21932_10_gram52_checked box21932_10_gram55_checked

def box21932_10_gram45 : Tree 12 := .split 4 0x5432813282714321 2 4 (-75791705211024) box21932_10_gram46 box21932_10_gram51
private theorem box21932_10_gram45_checked : box21932_10_gram45.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram37_right = true :=
  Tree.checkToFrom_split_eq box21932_10_gram45_run box21932_10_gram45_left_eq box21932_10_gram45_right_eq box21932_10_gram46_checked box21932_10_gram51_checked

def box21932_10_gram37 : Tree 12 := .split 27 0x537173215021213032107532813271327032827182317321213032108132827121303210813282718231213032102130321021303210 2 4 (-86068902480379) box21932_10_gram38 box21932_10_gram45
theorem box21932_10_gram37_checked : box21932_10_gram37.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram15_right = true :=
  Tree.checkToFrom_split_eq box21932_10_gram37_run box21932_10_gram37_left_eq box21932_10_gram37_right_eq box21932_10_gram38_checked box21932_10_gram45_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
