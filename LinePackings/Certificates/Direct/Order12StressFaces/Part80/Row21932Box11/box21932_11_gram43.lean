module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box11.Bounds

/-! # Gram checks for row 21932 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram17_right.bind (run row21932Orientation.signs 29 0x81328271813282717532813271327032827182317321213032108132827182312130321021303210813282718231213032102130321021303210))).map Grid.toRows)
private def box21932_11_gram43_run0 : Option (Grid 12) := box21932_11_gram43_run0Rows.map Grid.ofRows
private theorem box21932_11_gram43_run0_eq : (box21932_11_gram17_right.bind (run row21932Orientation.signs 29 0x81328271813282717532813271327032827182317321213032108132827182312130321021303210813282718231213032102130321021303210)) = box21932_11_gram43_run0 := by decide +kernel

private theorem box21932_11_gram43_run : box21932_11_gram17_right.bind (run row21932Orientation.signs 29 0x81328271813282717532813271327032827182317321213032108132827182312130321021303210813282718231213032102130321021303210) = box21932_11_gram43_run0 :=
  box21932_11_gram43_run0_eq

private def box21932_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram43_run0 0 0 2 4 (-86318618300132) false).map Grid.toRows)
private def box21932_11_gram43_left : Option (Grid 12) := box21932_11_gram43_leftRows.map Grid.ofRows
private theorem box21932_11_gram43_left_eq : splitChild? row21932Orientation.signs box21932_11_gram43_run0 0 0 2 4 (-86318618300132) false = box21932_11_gram43_left := by decide +kernel

private def box21932_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram43_run0 0 0 2 4 (-86318618300132) true).map Grid.toRows)
private def box21932_11_gram43_right : Option (Grid 12) := box21932_11_gram43_rightRows.map Grid.ofRows
private theorem box21932_11_gram43_right_eq : splitChild? row21932Orientation.signs box21932_11_gram43_run0 0 0 2 4 (-86318618300132) true = box21932_11_gram43_right := by decide +kernel

private def box21932_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram43_left.bind (run row21932Orientation.signs 5 0xa7434372803282714321))).map Grid.toRows)
private def box21932_11_gram44_run0 : Option (Grid 12) := box21932_11_gram44_run0Rows.map Grid.ofRows
private theorem box21932_11_gram44_run0_eq : (box21932_11_gram43_left.bind (run row21932Orientation.signs 5 0xa7434372803282714321)) = box21932_11_gram44_run0 := by decide +kernel

private theorem box21932_11_gram44_run : box21932_11_gram43_left.bind (run row21932Orientation.signs 5 0xa7434372803282714321) = box21932_11_gram44_run0 :=
  box21932_11_gram44_run0_eq

private def box21932_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram44_run0 0 0 2 4 (-96455726282638) false).map Grid.toRows)
private def box21932_11_gram44_left : Option (Grid 12) := box21932_11_gram44_leftRows.map Grid.ofRows
private theorem box21932_11_gram44_left_eq : splitChild? row21932Orientation.signs box21932_11_gram44_run0 0 0 2 4 (-96455726282638) false = box21932_11_gram44_left := by decide +kernel

private def box21932_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram44_run0 0 0 2 4 (-96455726282638) true).map Grid.toRows)
private def box21932_11_gram44_right : Option (Grid 12) := box21932_11_gram44_rightRows.map Grid.ofRows
private theorem box21932_11_gram44_right_eq : splitChild? row21932Orientation.signs box21932_11_gram44_run0 0 0 2 4 (-96455726282638) true = box21932_11_gram44_right := by decide +kernel

private def box21932_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram44_left.bind (run row21932Orientation.signs 32 0xa396a9b595baa5b9a9b595baa5b9a9b595739762a9609760921095baa5b9a9b595739163a04343a297627042a53253714031a96097606140921095baa5b9a9b571a495739163a243a04343a297627042a532a13253714031a96097606140921095baa086a9b571a4869395739163a24343a297627042a532a13298719571537140316190a96097609210a08671a486939163a24343a29762a342a142a0427042a1329871403161909760926091609210a674a27497649163a743a243867263724372607276426142704240314321))).map Grid.toRows)
private def box21932_11_gram45_run0 : Option (Grid 12) := box21932_11_gram45_run0Rows.map Grid.ofRows
private theorem box21932_11_gram45_run0_eq : (box21932_11_gram44_left.bind (run row21932Orientation.signs 32 0xa396a9b595baa5b9a9b595baa5b9a9b595739762a9609760921095baa5b9a9b595739163a04343a297627042a53253714031a96097606140921095baa5b9a9b571a495739163a243a04343a297627042a532a13253714031a96097606140921095baa086a9b571a4869395739163a24343a297627042a532a13298719571537140316190a96097609210a08671a486939163a24343a29762a342a142a0427042a1329871403161909760926091609210a674a27497649163a743a243867263724372607276426142704240314321)) = box21932_11_gram45_run0 := by decide +kernel

private def box21932_11_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram45_run0.bind (run row21932Orientation.signs 32 0xa396a9b595baa5b9a9b595baa5b9a9b595739762a9609760921095baa5b9a9b595739163a04343a297627042a53253714031a96097606140921095baa5b9a9b571a495739163a243a04343a297627042a532a13253714031a96097606140921095baa086a9b571a4869395739163a24343a297627042a532a13298719571537140316190a96097609210a08671a4))).map Grid.toRows)
private def box21932_11_gram45_run32 : Option (Grid 12) := box21932_11_gram45_run32Rows.map Grid.ofRows
private theorem box21932_11_gram45_run32_eq : (box21932_11_gram45_run0.bind (run row21932Orientation.signs 32 0xa396a9b595baa5b9a9b595baa5b9a9b595739762a9609760921095baa5b9a9b595739163a04343a297627042a53253714031a96097606140921095baa5b9a9b571a495739163a243a04343a297627042a532a13253714031a96097606140921095baa086a9b571a4869395739163a24343a297627042a532a13298719571537140316190a96097609210a08671a4)) = box21932_11_gram45_run32 := by decide +kernel

private def box21932_11_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram45_run32.bind (run row21932Orientation.signs 32 0xa396a9b595baa5b9a9b595baa5b9a9b595739762a9609760921095baa5b9a9b595739163a04343a297627042a53253714031a96097606140921095baa5b9a9b571a495739163a243a04343a29762))).map Grid.toRows)
private def box21932_11_gram45_run64 : Option (Grid 12) := box21932_11_gram45_run64Rows.map Grid.ofRows
private theorem box21932_11_gram45_run64_eq : (box21932_11_gram45_run32.bind (run row21932Orientation.signs 32 0xa396a9b595baa5b9a9b595baa5b9a9b595739762a9609760921095baa5b9a9b595739163a04343a297627042a53253714031a96097606140921095baa5b9a9b571a495739163a243a04343a29762)) = box21932_11_gram45_run64 := by decide +kernel

private def box21932_11_gram45_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram45_run64.bind (run row21932Orientation.signs 7 0xa396a9b595baa5b9a9b595baa5b9))).map Grid.toRows)
private def box21932_11_gram45_run96 : Option (Grid 12) := box21932_11_gram45_run96Rows.map Grid.ofRows
private theorem box21932_11_gram45_run96_eq : (box21932_11_gram45_run64.bind (run row21932Orientation.signs 7 0xa396a9b595baa5b9a9b595baa5b9)) = box21932_11_gram45_run96 := by decide +kernel

private theorem box21932_11_gram45_run : box21932_11_gram44_left.bind (run row21932Orientation.signs 103 0xa396a9b595baa5b9a9b595baa5b9a9b595739762a9609760921095baa5b9a9b595739163a04343a297627042a53253714031a96097606140921095baa5b9a9b571a495739163a243a04343a297627042a532a13253714031a96097606140921095baa086a9b571a4869395739163a24343a297627042a532a13298719571537140316190a96097609210a08671a486939163a24343a29762a342a142a0427042a1329871403161909760926091609210a674a27497649163a743a243867263724372607276426142704240314321) = box21932_11_gram45_run96 :=
  run_from_eq row21932Orientation.signs 32 71 0xa396a9b595baa5b9a9b595baa5b9a9b595739762a9609760921095baa5b9a9b595739163a04343a297627042a53253714031a96097606140921095baa5b9a9b571a495739163a243a04343a297627042a532a13253714031a96097606140921095baa086a9b571a4869395739163a24343a297627042a532a13298719571537140316190a96097609210a08671a486939163a24343a29762a342a142a0427042a1329871403161909760926091609210a674a27497649163a743a243867263724372607276426142704240314321 box21932_11_gram45_run0_eq (run_from_eq row21932Orientation.signs 32 39 0xa396a9b595baa5b9a9b595baa5b9a9b595739762a9609760921095baa5b9a9b595739163a04343a297627042a53253714031a96097606140921095baa5b9a9b571a495739163a243a04343a297627042a532a13253714031a96097606140921095baa086a9b571a4869395739163a24343a297627042a532a13298719571537140316190a96097609210a08671a4 box21932_11_gram45_run32_eq (run_from_eq row21932Orientation.signs 32 7 0xa396a9b595baa5b9a9b595baa5b9a9b595739762a9609760921095baa5b9a9b595739163a04343a297627042a53253714031a96097606140921095baa5b9a9b571a495739163a243a04343a29762 box21932_11_gram45_run64_eq (box21932_11_gram45_run96_eq)))

def box21932_11_gram45 : Tree 12 := .close 103 0xa396a9b595baa5b9a9b595baa5b9a9b595739762a9609760921095baa5b9a9b595739163a04343a297627042a53253714031a96097606140921095baa5b9a9b571a495739163a243a04343a297627042a532a13253714031a96097606140921095baa086a9b571a4869395739163a24343a297627042a532a13298719571537140316190a96097609210a08671a486939163a24343a29762a342a142a0427042a1329871403161909760926091609210a674a27497649163a743a243867263724372607276426142704240314321
private theorem box21932_11_gram45_checked : box21932_11_gram45.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram44_left = true :=
  Tree.checkToFrom_close_eq box21932_11_gram45_run (by decide +kernel)

private def box21932_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram44_right.bind (run row21932Orientation.signs 18 0xa96097609260a08660729762a042704240319210a674a274916386726372437276426142))).map Grid.toRows)
private def box21932_11_gram46_run0 : Option (Grid 12) := box21932_11_gram46_run0Rows.map Grid.ofRows
private theorem box21932_11_gram46_run0_eq : (box21932_11_gram44_right.bind (run row21932Orientation.signs 18 0xa96097609260a08660729762a042704240319210a674a274916386726372437276426142)) = box21932_11_gram46_run0 := by decide +kernel

private theorem box21932_11_gram46_run : box21932_11_gram44_right.bind (run row21932Orientation.signs 18 0xa96097609260a08660729762a042704240319210a674a274916386726372437276426142) = box21932_11_gram46_run0 :=
  box21932_11_gram46_run0_eq

private def box21932_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram46_run0 0 0 1 2 (95201045921563) false).map Grid.toRows)
private def box21932_11_gram46_left : Option (Grid 12) := box21932_11_gram46_leftRows.map Grid.ofRows
private theorem box21932_11_gram46_left_eq : splitChild? row21932Orientation.signs box21932_11_gram46_run0 0 0 1 2 (95201045921563) false = box21932_11_gram46_left := by decide +kernel

private def box21932_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram46_run0 0 0 1 2 (95201045921563) true).map Grid.toRows)
private def box21932_11_gram46_right : Option (Grid 12) := box21932_11_gram46_rightRows.map Grid.ofRows
private theorem box21932_11_gram46_right_eq : splitChild? row21932Orientation.signs box21932_11_gram46_run0 0 0 1 2 (95201045921563) true = box21932_11_gram46_right := by decide +kernel

private def box21932_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram46_left.bind (run row21932Orientation.signs 14 0x8032827181328271a784617275328432813282317321532143213210))).map Grid.toRows)
private def box21932_11_gram47_run0 : Option (Grid 12) := box21932_11_gram47_run0Rows.map Grid.ofRows
private theorem box21932_11_gram47_run0_eq : (box21932_11_gram46_left.bind (run row21932Orientation.signs 14 0x8032827181328271a784617275328432813282317321532143213210)) = box21932_11_gram47_run0 := by decide +kernel

private theorem box21932_11_gram47_run : box21932_11_gram46_left.bind (run row21932Orientation.signs 14 0x8032827181328271a784617275328432813282317321532143213210) = box21932_11_gram47_run0 :=
  box21932_11_gram47_run0_eq

private def box21932_11_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram47_run0 0 0 2 4 (-91387172291385) false).map Grid.toRows)
private def box21932_11_gram47_left : Option (Grid 12) := box21932_11_gram47_leftRows.map Grid.ofRows
private theorem box21932_11_gram47_left_eq : splitChild? row21932Orientation.signs box21932_11_gram47_run0 0 0 2 4 (-91387172291385) false = box21932_11_gram47_left := by decide +kernel

private def box21932_11_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram47_run0 0 0 2 4 (-91387172291385) true).map Grid.toRows)
private def box21932_11_gram47_right : Option (Grid 12) := box21932_11_gram47_rightRows.map Grid.ofRows
private theorem box21932_11_gram47_right_eq : splitChild? row21932Orientation.signs box21932_11_gram47_run0 0 0 2 4 (-91387172291385) true = box21932_11_gram47_right := by decide +kernel

private def box21932_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram47_left.bind (run row21932Orientation.signs 25 0x945395baa5b9a9b59573a53295719761a9609460a086a674a2749163a2438672637260727642a34271426142704254214321))).map Grid.toRows)
private def box21932_11_gram48_run0 : Option (Grid 12) := box21932_11_gram48_run0Rows.map Grid.ofRows
private theorem box21932_11_gram48_run0_eq : (box21932_11_gram47_left.bind (run row21932Orientation.signs 25 0x945395baa5b9a9b59573a53295719761a9609460a086a674a2749163a2438672637260727642a34271426142704254214321)) = box21932_11_gram48_run0 := by decide +kernel

private theorem box21932_11_gram48_run : box21932_11_gram47_left.bind (run row21932Orientation.signs 25 0x945395baa5b9a9b59573a53295719761a9609460a086a674a2749163a2438672637260727642a34271426142704254214321) = box21932_11_gram48_run0 :=
  box21932_11_gram48_run0_eq

def box21932_11_gram48 : Tree 12 := .close 25 0x945395baa5b9a9b59573a53295719761a9609460a086a674a2749163a2438672637260727642a34271426142704254214321
private theorem box21932_11_gram48_checked : box21932_11_gram48.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram47_left = true :=
  Tree.checkToFrom_close_eq box21932_11_gram48_run (by decide +kernel)

private def box21932_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram47_right.bind (run row21932Orientation.signs 28 0x63a9a9b5a53295baa5b9a9b59573a342a53295719761a960a086a674a2749163a2438672637260727642a342734271426142a04270424321))).map Grid.toRows)
private def box21932_11_gram49_run0 : Option (Grid 12) := box21932_11_gram49_run0Rows.map Grid.ofRows
private theorem box21932_11_gram49_run0_eq : (box21932_11_gram47_right.bind (run row21932Orientation.signs 28 0x63a9a9b5a53295baa5b9a9b59573a342a53295719761a960a086a674a2749163a2438672637260727642a342734271426142a04270424321)) = box21932_11_gram49_run0 := by decide +kernel

private theorem box21932_11_gram49_run : box21932_11_gram47_right.bind (run row21932Orientation.signs 28 0x63a9a9b5a53295baa5b9a9b59573a342a53295719761a960a086a674a2749163a2438672637260727642a342734271426142a04270424321) = box21932_11_gram49_run0 :=
  box21932_11_gram49_run0_eq

def box21932_11_gram49 : Tree 12 := .close 28 0x63a9a9b5a53295baa5b9a9b59573a342a53295719761a960a086a674a2749163a2438672637260727642a342734271426142a04270424321
private theorem box21932_11_gram49_checked : box21932_11_gram49.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram47_right = true :=
  Tree.checkToFrom_close_eq box21932_11_gram49_run (by decide +kernel)

def box21932_11_gram47 : Tree 12 := .split 14 0x8032827181328271a784617275328432813282317321532143213210 2 4 (-91387172291385) box21932_11_gram48 box21932_11_gram49
private theorem box21932_11_gram47_checked : box21932_11_gram47.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram46_left = true :=
  Tree.checkToFrom_split_eq box21932_11_gram47_run box21932_11_gram47_left_eq box21932_11_gram47_right_eq box21932_11_gram48_checked box21932_11_gram49_checked

private def box21932_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram46_right.bind (run row21932Orientation.signs 32 0xa5b9a9b595739762a5327532976173215321a960213092103210a5b9a086a9b57385a674a274a573957380739163a743a243867263724372617260729762a342614270427532713270328271853182314031732153214321213092103210))).map Grid.toRows)
private def box21932_11_gram50_run0 : Option (Grid 12) := box21932_11_gram50_run0Rows.map Grid.ofRows
private theorem box21932_11_gram50_run0_eq : (box21932_11_gram46_right.bind (run row21932Orientation.signs 32 0xa5b9a9b595739762a5327532976173215321a960213092103210a5b9a086a9b57385a674a274a573957380739163a743a243867263724372617260729762a342614270427532713270328271853182314031732153214321213092103210)) = box21932_11_gram50_run0 := by decide +kernel

private def box21932_11_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram50_run0.bind (run row21932Orientation.signs 15 0xa5b9a9b595739762a5327532976173215321a960213092103210a5b9a086))).map Grid.toRows)
private def box21932_11_gram50_run32 : Option (Grid 12) := box21932_11_gram50_run32Rows.map Grid.ofRows
private theorem box21932_11_gram50_run32_eq : (box21932_11_gram50_run0.bind (run row21932Orientation.signs 15 0xa5b9a9b595739762a5327532976173215321a960213092103210a5b9a086)) = box21932_11_gram50_run32 := by decide +kernel

private theorem box21932_11_gram50_run : box21932_11_gram46_right.bind (run row21932Orientation.signs 47 0xa5b9a9b595739762a5327532976173215321a960213092103210a5b9a086a9b57385a674a274a573957380739163a743a243867263724372617260729762a342614270427532713270328271853182314031732153214321213092103210) = box21932_11_gram50_run32 :=
  run_from_eq row21932Orientation.signs 32 15 0xa5b9a9b595739762a5327532976173215321a960213092103210a5b9a086a9b57385a674a274a573957380739163a743a243867263724372617260729762a342614270427532713270328271853182314031732153214321213092103210 box21932_11_gram50_run0_eq (box21932_11_gram50_run32_eq)

def box21932_11_gram50 : Tree 12 := .close 47 0xa5b9a9b595739762a5327532976173215321a960213092103210a5b9a086a9b57385a674a274a573957380739163a743a243867263724372617260729762a342614270427532713270328271853182314031732153214321213092103210
private theorem box21932_11_gram50_checked : box21932_11_gram50.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram46_right = true :=
  Tree.checkToFrom_close_eq box21932_11_gram50_run (by decide +kernel)

def box21932_11_gram46 : Tree 12 := .split 18 0xa96097609260a08660729762a042704240319210a674a274916386726372437276426142 1 2 (95201045921563) box21932_11_gram47 box21932_11_gram50
private theorem box21932_11_gram46_checked : box21932_11_gram46.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram44_right = true :=
  Tree.checkToFrom_split_eq box21932_11_gram46_run box21932_11_gram46_left_eq box21932_11_gram46_right_eq box21932_11_gram47_checked box21932_11_gram50_checked

def box21932_11_gram44 : Tree 12 := .split 5 0xa7434372803282714321 2 4 (-96455726282638) box21932_11_gram45 box21932_11_gram46
private theorem box21932_11_gram44_checked : box21932_11_gram44.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram43_left = true :=
  Tree.checkToFrom_split_eq box21932_11_gram44_run box21932_11_gram44_left_eq box21932_11_gram44_right_eq box21932_11_gram45_checked box21932_11_gram46_checked

private def box21932_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram43_right.bind (run row21932Orientation.signs 2 0x54314321))).map Grid.toRows)
private def box21932_11_gram51_run0 : Option (Grid 12) := box21932_11_gram51_run0Rows.map Grid.ofRows
private theorem box21932_11_gram51_run0_eq : (box21932_11_gram43_right.bind (run row21932Orientation.signs 2 0x54314321)) = box21932_11_gram51_run0 := by decide +kernel

private theorem box21932_11_gram51_run : box21932_11_gram43_right.bind (run row21932Orientation.signs 2 0x54314321) = box21932_11_gram51_run0 :=
  box21932_11_gram51_run0_eq

private def box21932_11_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram51_run0 0 0 2 4 (-76181510317627) false).map Grid.toRows)
private def box21932_11_gram51_left : Option (Grid 12) := box21932_11_gram51_leftRows.map Grid.ofRows
private theorem box21932_11_gram51_left_eq : splitChild? row21932Orientation.signs box21932_11_gram51_run0 0 0 2 4 (-76181510317627) false = box21932_11_gram51_left := by decide +kernel

private def box21932_11_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram51_run0 0 0 2 4 (-76181510317627) true).map Grid.toRows)
private def box21932_11_gram51_right : Option (Grid 12) := box21932_11_gram51_rightRows.map Grid.ofRows
private theorem box21932_11_gram51_right_eq : splitChild? row21932Orientation.signs box21932_11_gram51_run0 0 0 2 4 (-76181510317627) true = box21932_11_gram51_right := by decide +kernel

private def box21932_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram51_left.bind (run row21932Orientation.signs 5 0x94606072764270424031))).map Grid.toRows)
private def box21932_11_gram52_run0 : Option (Grid 12) := box21932_11_gram52_run0Rows.map Grid.ofRows
private theorem box21932_11_gram52_run0_eq : (box21932_11_gram51_left.bind (run row21932Orientation.signs 5 0x94606072764270424031)) = box21932_11_gram52_run0 := by decide +kernel

private theorem box21932_11_gram52_run : box21932_11_gram51_left.bind (run row21932Orientation.signs 5 0x94606072764270424031) = box21932_11_gram52_run0 :=
  box21932_11_gram52_run0_eq

private def box21932_11_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram52_run0 0 0 1 2 (95201045921563) false).map Grid.toRows)
private def box21932_11_gram52_left : Option (Grid 12) := box21932_11_gram52_leftRows.map Grid.ofRows
private theorem box21932_11_gram52_left_eq : splitChild? row21932Orientation.signs box21932_11_gram52_run0 0 0 1 2 (95201045921563) false = box21932_11_gram52_left := by decide +kernel

private def box21932_11_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram52_run0 0 0 1 2 (95201045921563) true).map Grid.toRows)
private def box21932_11_gram52_right : Option (Grid 12) := box21932_11_gram52_rightRows.map Grid.ofRows
private theorem box21932_11_gram52_right_eq : splitChild? row21932Orientation.signs box21932_11_gram52_run0 0 0 1 2 (95201045921563) true = box21932_11_gram52_right := by decide +kernel

private def box21932_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram52_left.bind (run row21932Orientation.signs 31 0xa27481328032987182719761a784849391439762614275328432813282719860946092409043867261727142813280328231403173215321432150213210))).map Grid.toRows)
private def box21932_11_gram53_run0 : Option (Grid 12) := box21932_11_gram53_run0Rows.map Grid.ofRows
private theorem box21932_11_gram53_run0_eq : (box21932_11_gram52_left.bind (run row21932Orientation.signs 31 0xa27481328032987182719761a784849391439762614275328432813282719860946092409043867261727142813280328231403173215321432150213210)) = box21932_11_gram53_run0 := by decide +kernel

private theorem box21932_11_gram53_run : box21932_11_gram52_left.bind (run row21932Orientation.signs 31 0xa27481328032987182719761a784849391439762614275328432813282719860946092409043867261727142813280328231403173215321432150213210) = box21932_11_gram53_run0 :=
  box21932_11_gram53_run0_eq

private def box21932_11_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram53_run0 0 0 2 4 (-81250064308880) false).map Grid.toRows)
private def box21932_11_gram53_left : Option (Grid 12) := box21932_11_gram53_leftRows.map Grid.ofRows
private theorem box21932_11_gram53_left_eq : splitChild? row21932Orientation.signs box21932_11_gram53_run0 0 0 2 4 (-81250064308880) false = box21932_11_gram53_left := by decide +kernel

private def box21932_11_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram53_run0 0 0 2 4 (-81250064308880) true).map Grid.toRows)
private def box21932_11_gram53_right : Option (Grid 12) := box21932_11_gram53_rightRows.map Grid.ofRows
private theorem box21932_11_gram53_right_eq : splitChild? row21932Orientation.signs box21932_11_gram53_run0 0 0 2 4 (-81250064308880) true = box21932_11_gram53_right := by decide +kernel

private def box21932_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram53_left.bind (run row21932Orientation.signs 32 0x659395baa5b9a587a9b58571a96095baa5b9a9b5a0548132a96095baa5b9a587a086a9b595438032957185718271a9609460a5b9a587a086a9b5954390436572a042a53275328132803286719571857182719761a9609460a086a674a2749163a743a243904386726372607276426542a342734271426142a0427042403154214321))).map Grid.toRows)
private def box21932_11_gram54_run0 : Option (Grid 12) := box21932_11_gram54_run0Rows.map Grid.ofRows
private theorem box21932_11_gram54_run0_eq : (box21932_11_gram53_left.bind (run row21932Orientation.signs 32 0x659395baa5b9a587a9b58571a96095baa5b9a9b5a0548132a96095baa5b9a587a086a9b595438032957185718271a9609460a5b9a587a086a9b5954390436572a042a53275328132803286719571857182719761a9609460a086a674a2749163a743a243904386726372607276426542a342734271426142a0427042403154214321)) = box21932_11_gram54_run0 := by decide +kernel

private def box21932_11_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram54_run0.bind (run row21932Orientation.signs 32 0x659395baa5b9a587a9b58571a96095baa5b9a9b5a0548132a96095baa5b9a587a086a9b595438032957185718271a9609460a5b9a587a086a9b5954390436572a042))).map Grid.toRows)
private def box21932_11_gram54_run32 : Option (Grid 12) := box21932_11_gram54_run32Rows.map Grid.ofRows
private theorem box21932_11_gram54_run32_eq : (box21932_11_gram54_run0.bind (run row21932Orientation.signs 32 0x659395baa5b9a587a9b58571a96095baa5b9a9b5a0548132a96095baa5b9a587a086a9b595438032957185718271a9609460a5b9a587a086a9b5954390436572a042)) = box21932_11_gram54_run32 := by decide +kernel

private def box21932_11_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram54_run32.bind (run row21932Orientation.signs 1 0x6593))).map Grid.toRows)
private def box21932_11_gram54_run64 : Option (Grid 12) := box21932_11_gram54_run64Rows.map Grid.ofRows
private theorem box21932_11_gram54_run64_eq : (box21932_11_gram54_run32.bind (run row21932Orientation.signs 1 0x6593)) = box21932_11_gram54_run64 := by decide +kernel

private theorem box21932_11_gram54_run : box21932_11_gram53_left.bind (run row21932Orientation.signs 65 0x659395baa5b9a587a9b58571a96095baa5b9a9b5a0548132a96095baa5b9a587a086a9b595438032957185718271a9609460a5b9a587a086a9b5954390436572a042a53275328132803286719571857182719761a9609460a086a674a2749163a743a243904386726372607276426542a342734271426142a0427042403154214321) = box21932_11_gram54_run64 :=
  run_from_eq row21932Orientation.signs 32 33 0x659395baa5b9a587a9b58571a96095baa5b9a9b5a0548132a96095baa5b9a587a086a9b595438032957185718271a9609460a5b9a587a086a9b5954390436572a042a53275328132803286719571857182719761a9609460a086a674a2749163a743a243904386726372607276426542a342734271426142a0427042403154214321 box21932_11_gram54_run0_eq (run_from_eq row21932Orientation.signs 32 1 0x659395baa5b9a587a9b58571a96095baa5b9a9b5a0548132a96095baa5b9a587a086a9b595438032957185718271a9609460a5b9a587a086a9b5954390436572a042 box21932_11_gram54_run32_eq (box21932_11_gram54_run64_eq))

def box21932_11_gram54 : Tree 12 := .close 65 0x659395baa5b9a587a9b58571a96095baa5b9a9b5a0548132a96095baa5b9a587a086a9b595438032957185718271a9609460a5b9a587a086a9b5954390436572a042a53275328132803286719571857182719761a9609460a086a674a2749163a743a243904386726372607276426542a342734271426142a0427042403154214321
private theorem box21932_11_gram54_checked : box21932_11_gram54.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram53_left = true :=
  Tree.checkToFrom_close_eq box21932_11_gram54_run (by decide +kernel)

private def box21932_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram53_right.bind (run row21932Orientation.signs 32 0x40a990a6a096a9b5a054a96095baa5b9a9b5a054a96095baa5b9a587a9b5a0548571a96095baa5b9a9b5a054a96095baa5b9a587a086a9b581328671857182718021a960a5b9a587a086a9b5a674954381328032867185718271a96094609510a587a086a784a674904375328432813280328671857182719460a784849360727642734271426142a04270428432405154214321))).map Grid.toRows)
private def box21932_11_gram55_run0 : Option (Grid 12) := box21932_11_gram55_run0Rows.map Grid.ofRows
private theorem box21932_11_gram55_run0_eq : (box21932_11_gram53_right.bind (run row21932Orientation.signs 32 0x40a990a6a096a9b5a054a96095baa5b9a9b5a054a96095baa5b9a587a9b5a0548571a96095baa5b9a9b5a054a96095baa5b9a587a086a9b581328671857182718021a960a5b9a587a086a9b5a674954381328032867185718271a96094609510a587a086a784a674904375328432813280328671857182719460a784849360727642734271426142a04270428432405154214321)) = box21932_11_gram55_run0 := by decide +kernel

private def box21932_11_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram55_run0.bind (run row21932Orientation.signs 32 0x40a990a6a096a9b5a054a96095baa5b9a9b5a054a96095baa5b9a587a9b5a0548571a96095baa5b9a9b5a054a96095baa5b9a587a086a9b581328671857182718021a960a5b9a587a086a9b5a674954381328032))).map Grid.toRows)
private def box21932_11_gram55_run32 : Option (Grid 12) := box21932_11_gram55_run32Rows.map Grid.ofRows
private theorem box21932_11_gram55_run32_eq : (box21932_11_gram55_run0.bind (run row21932Orientation.signs 32 0x40a990a6a096a9b5a054a96095baa5b9a9b5a054a96095baa5b9a587a9b5a0548571a96095baa5b9a9b5a054a96095baa5b9a587a086a9b581328671857182718021a960a5b9a587a086a9b5a674954381328032)) = box21932_11_gram55_run32 := by decide +kernel

private def box21932_11_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram55_run32.bind (run row21932Orientation.signs 10 0x40a990a6a096a9b5a054a96095baa5b9a9b5a054))).map Grid.toRows)
private def box21932_11_gram55_run64 : Option (Grid 12) := box21932_11_gram55_run64Rows.map Grid.ofRows
private theorem box21932_11_gram55_run64_eq : (box21932_11_gram55_run32.bind (run row21932Orientation.signs 10 0x40a990a6a096a9b5a054a96095baa5b9a9b5a054)) = box21932_11_gram55_run64 := by decide +kernel

private theorem box21932_11_gram55_run : box21932_11_gram53_right.bind (run row21932Orientation.signs 74 0x40a990a6a096a9b5a054a96095baa5b9a9b5a054a96095baa5b9a587a9b5a0548571a96095baa5b9a9b5a054a96095baa5b9a587a086a9b581328671857182718021a960a5b9a587a086a9b5a674954381328032867185718271a96094609510a587a086a784a674904375328432813280328671857182719460a784849360727642734271426142a04270428432405154214321) = box21932_11_gram55_run64 :=
  run_from_eq row21932Orientation.signs 32 42 0x40a990a6a096a9b5a054a96095baa5b9a9b5a054a96095baa5b9a587a9b5a0548571a96095baa5b9a9b5a054a96095baa5b9a587a086a9b581328671857182718021a960a5b9a587a086a9b5a674954381328032867185718271a96094609510a587a086a784a674904375328432813280328671857182719460a784849360727642734271426142a04270428432405154214321 box21932_11_gram55_run0_eq (run_from_eq row21932Orientation.signs 32 10 0x40a990a6a096a9b5a054a96095baa5b9a9b5a054a96095baa5b9a587a9b5a0548571a96095baa5b9a9b5a054a96095baa5b9a587a086a9b581328671857182718021a960a5b9a587a086a9b5a674954381328032 box21932_11_gram55_run32_eq (box21932_11_gram55_run64_eq))

def box21932_11_gram55 : Tree 12 := .close 74 0x40a990a6a096a9b5a054a96095baa5b9a9b5a054a96095baa5b9a587a9b5a0548571a96095baa5b9a9b5a054a96095baa5b9a587a086a9b581328671857182718021a960a5b9a587a086a9b5a674954381328032867185718271a96094609510a587a086a784a674904375328432813280328671857182719460a784849360727642734271426142a04270428432405154214321
private theorem box21932_11_gram55_checked : box21932_11_gram55.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram53_right = true :=
  Tree.checkToFrom_close_eq box21932_11_gram55_run (by decide +kernel)

def box21932_11_gram53 : Tree 12 := .split 31 0xa27481328032987182719761a784849391439762614275328432813282719860946092409043867261727142813280328231403173215321432150213210 2 4 (-81250064308880) box21932_11_gram54 box21932_11_gram55
private theorem box21932_11_gram53_checked : box21932_11_gram53.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram52_left = true :=
  Tree.checkToFrom_split_eq box21932_11_gram53_run box21932_11_gram53_left_eq box21932_11_gram53_right_eq box21932_11_gram54_checked box21932_11_gram55_checked

private def box21932_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram52_right.bind (run row21932Orientation.signs 32 0x63a9a9b59573a34295baa5b9a587a286a9b5738595738571537197618521a9603210a587a0867385a78480739163867284726372607261427042853275328132713270328271823140318521732153214321213032107385a274617281327132827185318231532121303210))).map Grid.toRows)
private def box21932_11_gram56_run0 : Option (Grid 12) := box21932_11_gram56_run0Rows.map Grid.ofRows
private theorem box21932_11_gram56_run0_eq : (box21932_11_gram52_right.bind (run row21932Orientation.signs 32 0x63a9a9b59573a34295baa5b9a587a286a9b5738595738571537197618521a9603210a587a0867385a78480739163867284726372607261427042853275328132713270328271823140318521732153214321213032107385a274617281327132827185318231532121303210)) = box21932_11_gram56_run0 := by decide +kernel

private def box21932_11_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram56_run0.bind (run row21932Orientation.signs 22 0x63a9a9b59573a34295baa5b9a587a286a9b5738595738571537197618521a9603210a587a0867385a7848073))).map Grid.toRows)
private def box21932_11_gram56_run32 : Option (Grid 12) := box21932_11_gram56_run32Rows.map Grid.ofRows
private theorem box21932_11_gram56_run32_eq : (box21932_11_gram56_run0.bind (run row21932Orientation.signs 22 0x63a9a9b59573a34295baa5b9a587a286a9b5738595738571537197618521a9603210a587a0867385a7848073)) = box21932_11_gram56_run32 := by decide +kernel

private theorem box21932_11_gram56_run : box21932_11_gram52_right.bind (run row21932Orientation.signs 54 0x63a9a9b59573a34295baa5b9a587a286a9b5738595738571537197618521a9603210a587a0867385a78480739163867284726372607261427042853275328132713270328271823140318521732153214321213032107385a274617281327132827185318231532121303210) = box21932_11_gram56_run32 :=
  run_from_eq row21932Orientation.signs 32 22 0x63a9a9b59573a34295baa5b9a587a286a9b5738595738571537197618521a9603210a587a0867385a78480739163867284726372607261427042853275328132713270328271823140318521732153214321213032107385a274617281327132827185318231532121303210 box21932_11_gram56_run0_eq (box21932_11_gram56_run32_eq)

def box21932_11_gram56 : Tree 12 := .close 54 0x63a9a9b59573a34295baa5b9a587a286a9b5738595738571537197618521a9603210a587a0867385a78480739163867284726372607261427042853275328132713270328271823140318521732153214321213032107385a274617281327132827185318231532121303210
private theorem box21932_11_gram56_checked : box21932_11_gram56.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram52_right = true :=
  Tree.checkToFrom_close_eq box21932_11_gram56_run (by decide +kernel)

def box21932_11_gram52 : Tree 12 := .split 5 0x94606072764270424031 1 2 (95201045921563) box21932_11_gram53 box21932_11_gram56
private theorem box21932_11_gram52_checked : box21932_11_gram52.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram51_left = true :=
  Tree.checkToFrom_split_eq box21932_11_gram52_run box21932_11_gram52_left_eq box21932_11_gram52_right_eq box21932_11_gram53_checked box21932_11_gram56_checked

private def box21932_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram51_right.bind (run row21932Orientation.signs 6 0x946061726072764270424031))).map Grid.toRows)
private def box21932_11_gram57_run0 : Option (Grid 12) := box21932_11_gram57_run0Rows.map Grid.ofRows
private theorem box21932_11_gram57_run0_eq : (box21932_11_gram51_right.bind (run row21932Orientation.signs 6 0x946061726072764270424031)) = box21932_11_gram57_run0 := by decide +kernel

private theorem box21932_11_gram57_run : box21932_11_gram51_right.bind (run row21932Orientation.signs 6 0x946061726072764270424031) = box21932_11_gram57_run0 :=
  box21932_11_gram57_run0_eq

private def box21932_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram57_run0 0 0 1 2 (95201045921563) false).map Grid.toRows)
private def box21932_11_gram57_left : Option (Grid 12) := box21932_11_gram57_leftRows.map Grid.ofRows
private theorem box21932_11_gram57_left_eq : splitChild? row21932Orientation.signs box21932_11_gram57_run0 0 0 1 2 (95201045921563) false = box21932_11_gram57_left := by decide +kernel

private def box21932_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram57_run0 0 0 1 2 (95201045921563) true).map Grid.toRows)
private def box21932_11_gram57_right : Option (Grid 12) := box21932_11_gram57_rightRows.map Grid.ofRows
private theorem box21932_11_gram57_right_eq : splitChild? row21932Orientation.signs box21932_11_gram57_run0 0 0 1 2 (95201045921563) true = box21932_11_gram57_right := by decide +kernel

private def box21932_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram57_left.bind (run row21932Orientation.signs 31 0x8132867182719860a587a0868675a78481328032857182719460904375328432813260726542734271426142704240518231542173215321432150213210))).map Grid.toRows)
private def box21932_11_gram58_run0 : Option (Grid 12) := box21932_11_gram58_run0Rows.map Grid.ofRows
private theorem box21932_11_gram58_run0_eq : (box21932_11_gram57_left.bind (run row21932Orientation.signs 31 0x8132867182719860a587a0868675a78481328032857182719460904375328432813260726542734271426142704240518231542173215321432150213210)) = box21932_11_gram58_run0 := by decide +kernel

private theorem box21932_11_gram58_run : box21932_11_gram57_left.bind (run row21932Orientation.signs 31 0x8132867182719860a587a0868675a78481328032857182719460904375328432813260726542734271426142704240518231542173215321432150213210) = box21932_11_gram58_run0 :=
  box21932_11_gram58_run0_eq

private def box21932_11_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram58_run0 0 0 2 4 (-71112956326374) false).map Grid.toRows)
private def box21932_11_gram58_left : Option (Grid 12) := box21932_11_gram58_leftRows.map Grid.ofRows
private theorem box21932_11_gram58_left_eq : splitChild? row21932Orientation.signs box21932_11_gram58_run0 0 0 2 4 (-71112956326374) false = box21932_11_gram58_left := by decide +kernel

private def box21932_11_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram58_run0 0 0 2 4 (-71112956326374) true).map Grid.toRows)
private def box21932_11_gram58_right : Option (Grid 12) := box21932_11_gram58_rightRows.map Grid.ofRows
private theorem box21932_11_gram58_right_eq : splitChild? row21932Orientation.signs box21932_11_gram58_run0 0 0 2 4 (-71112956326374) true = box21932_11_gram58_right := by decide +kernel

private def box21932_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram58_left.bind (run row21932Orientation.signs 32 0xa685867585a46593849354939853945395baa5b9a587a9b58571a94095baa5b9a587a086a9b5a0549543813286718571827198609460a940a5b9a587a086a9b5a784849395439043753284328132867185718271a9609460a587a0868675a784a054849390436372607276426542734271426142704284328571405154214321))).map Grid.toRows)
private def box21932_11_gram59_run0 : Option (Grid 12) := box21932_11_gram59_run0Rows.map Grid.ofRows
private theorem box21932_11_gram59_run0_eq : (box21932_11_gram58_left.bind (run row21932Orientation.signs 32 0xa685867585a46593849354939853945395baa5b9a587a9b58571a94095baa5b9a587a086a9b5a0549543813286718571827198609460a940a5b9a587a086a9b5a784849395439043753284328132867185718271a9609460a587a0868675a784a054849390436372607276426542734271426142704284328571405154214321)) = box21932_11_gram59_run0 := by decide +kernel

private def box21932_11_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram59_run0.bind (run row21932Orientation.signs 32 0xa685867585a46593849354939853945395baa5b9a587a9b58571a94095baa5b9a587a086a9b5a0549543813286718571827198609460a940a5b9a587a086a9b5))).map Grid.toRows)
private def box21932_11_gram59_run32 : Option (Grid 12) := box21932_11_gram59_run32Rows.map Grid.ofRows
private theorem box21932_11_gram59_run32_eq : (box21932_11_gram59_run0.bind (run row21932Orientation.signs 32 0xa685867585a46593849354939853945395baa5b9a587a9b58571a94095baa5b9a587a086a9b5a0549543813286718571827198609460a940a5b9a587a086a9b5)) = box21932_11_gram59_run32 := by decide +kernel

private theorem box21932_11_gram59_run : box21932_11_gram58_left.bind (run row21932Orientation.signs 64 0xa685867585a46593849354939853945395baa5b9a587a9b58571a94095baa5b9a587a086a9b5a0549543813286718571827198609460a940a5b9a587a086a9b5a784849395439043753284328132867185718271a9609460a587a0868675a784a054849390436372607276426542734271426142704284328571405154214321) = box21932_11_gram59_run32 :=
  run_from_eq row21932Orientation.signs 32 32 0xa685867585a46593849354939853945395baa5b9a587a9b58571a94095baa5b9a587a086a9b5a0549543813286718571827198609460a940a5b9a587a086a9b5a784849395439043753284328132867185718271a9609460a587a0868675a784a054849390436372607276426542734271426142704284328571405154214321 box21932_11_gram59_run0_eq (box21932_11_gram59_run32_eq)

def box21932_11_gram59 : Tree 12 := .close 64 0xa685867585a46593849354939853945395baa5b9a587a9b58571a94095baa5b9a587a086a9b5a0549543813286718571827198609460a940a5b9a587a086a9b5a784849395439043753284328132867185718271a9609460a587a0868675a784a054849390436372607276426542734271426142704284328571405154214321
private theorem box21932_11_gram59_checked : box21932_11_gram59.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram58_left = true :=
  Tree.checkToFrom_close_eq box21932_11_gram59_run (by decide +kernel)

private def box21932_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram58_right.bind (run row21932Orientation.signs 32 0x40a9a096a9b5a974a754a054a75395439043542143219760946095baa5b9a5864276a9b58675954390436072976276426542a3427342704286718571405154214321a5609460a940a08642768675a2647164a05492439043607276426542614270428571405154214321))).map Grid.toRows)
private def box21932_11_gram60_run0 : Option (Grid 12) := box21932_11_gram60_run0Rows.map Grid.ofRows
private theorem box21932_11_gram60_run0_eq : (box21932_11_gram58_right.bind (run row21932Orientation.signs 32 0x40a9a096a9b5a974a754a054a75395439043542143219760946095baa5b9a5864276a9b58675954390436072976276426542a3427342704286718571405154214321a5609460a940a08642768675a2647164a05492439043607276426542614270428571405154214321)) = box21932_11_gram60_run0 := by decide +kernel

private def box21932_11_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram60_run0.bind (run row21932Orientation.signs 21 0x40a9a096a9b5a974a754a054a75395439043542143219760946095baa5b9a5864276a9b5867595439043))).map Grid.toRows)
private def box21932_11_gram60_run32 : Option (Grid 12) := box21932_11_gram60_run32Rows.map Grid.ofRows
private theorem box21932_11_gram60_run32_eq : (box21932_11_gram60_run0.bind (run row21932Orientation.signs 21 0x40a9a096a9b5a974a754a054a75395439043542143219760946095baa5b9a5864276a9b5867595439043)) = box21932_11_gram60_run32 := by decide +kernel

private theorem box21932_11_gram60_run : box21932_11_gram58_right.bind (run row21932Orientation.signs 53 0x40a9a096a9b5a974a754a054a75395439043542143219760946095baa5b9a5864276a9b58675954390436072976276426542a3427342704286718571405154214321a5609460a940a08642768675a2647164a05492439043607276426542614270428571405154214321) = box21932_11_gram60_run32 :=
  run_from_eq row21932Orientation.signs 32 21 0x40a9a096a9b5a974a754a054a75395439043542143219760946095baa5b9a5864276a9b58675954390436072976276426542a3427342704286718571405154214321a5609460a940a08642768675a2647164a05492439043607276426542614270428571405154214321 box21932_11_gram60_run0_eq (box21932_11_gram60_run32_eq)

def box21932_11_gram60 : Tree 12 := .close 53 0x40a9a096a9b5a974a754a054a75395439043542143219760946095baa5b9a5864276a9b58675954390436072976276426542a3427342704286718571405154214321a5609460a940a08642768675a2647164a05492439043607276426542614270428571405154214321
private theorem box21932_11_gram60_checked : box21932_11_gram60.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram58_right = true :=
  Tree.checkToFrom_close_eq box21932_11_gram60_run (by decide +kernel)

def box21932_11_gram58 : Tree 12 := .split 31 0x8132867182719860a587a0868675a78481328032857182719460904375328432813260726542734271426142704240518231542173215321432150213210 2 4 (-71112956326374) box21932_11_gram59 box21932_11_gram60
private theorem box21932_11_gram58_checked : box21932_11_gram58.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram57_left = true :=
  Tree.checkToFrom_split_eq box21932_11_gram58_run box21932_11_gram58_left_eq box21932_11_gram58_right_eq box21932_11_gram59_checked box21932_11_gram60_checked

private def box21932_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram57_right.bind (run row21932Orientation.signs 32 0x40a990a6a096a9b5a0549573904397629761732153219460a94092402130321095baa5b9a587a086a9b57385957380739163924390438672637260727142614270428532753270328271976140518231852154217321532143215021a960946021303210a587a0867385a78485738273807391639043867263726072714261427042753284328132703282714051853182315421732153214321502121303210))).map Grid.toRows)
private def box21932_11_gram61_run0 : Option (Grid 12) := box21932_11_gram61_run0Rows.map Grid.ofRows
private theorem box21932_11_gram61_run0_eq : (box21932_11_gram57_right.bind (run row21932Orientation.signs 32 0x40a990a6a096a9b5a0549573904397629761732153219460a94092402130321095baa5b9a587a086a9b57385957380739163924390438672637260727142614270428532753270328271976140518231852154217321532143215021a960946021303210a587a0867385a78485738273807391639043867263726072714261427042753284328132703282714051853182315421732153214321502121303210)) = box21932_11_gram61_run0 := by decide +kernel

private def box21932_11_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram61_run0.bind (run row21932Orientation.signs 32 0x40a990a6a096a9b5a0549573904397629761732153219460a94092402130321095baa5b9a587a086a9b57385957380739163924390438672637260727142614270428532753270328271976140518231852154217321532143215021a9609460))).map Grid.toRows)
private def box21932_11_gram61_run32 : Option (Grid 12) := box21932_11_gram61_run32Rows.map Grid.ofRows
private theorem box21932_11_gram61_run32_eq : (box21932_11_gram61_run0.bind (run row21932Orientation.signs 32 0x40a990a6a096a9b5a0549573904397629761732153219460a94092402130321095baa5b9a587a086a9b57385957380739163924390438672637260727142614270428532753270328271976140518231852154217321532143215021a9609460)) = box21932_11_gram61_run32 := by decide +kernel

private def box21932_11_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram61_run32.bind (run row21932Orientation.signs 16 0x40a990a6a096a9b5a0549573904397629761732153219460a940924021303210))).map Grid.toRows)
private def box21932_11_gram61_run64 : Option (Grid 12) := box21932_11_gram61_run64Rows.map Grid.ofRows
private theorem box21932_11_gram61_run64_eq : (box21932_11_gram61_run32.bind (run row21932Orientation.signs 16 0x40a990a6a096a9b5a0549573904397629761732153219460a940924021303210)) = box21932_11_gram61_run64 := by decide +kernel

private theorem box21932_11_gram61_run : box21932_11_gram57_right.bind (run row21932Orientation.signs 80 0x40a990a6a096a9b5a0549573904397629761732153219460a94092402130321095baa5b9a587a086a9b57385957380739163924390438672637260727142614270428532753270328271976140518231852154217321532143215021a960946021303210a587a0867385a78485738273807391639043867263726072714261427042753284328132703282714051853182315421732153214321502121303210) = box21932_11_gram61_run64 :=
  run_from_eq row21932Orientation.signs 32 48 0x40a990a6a096a9b5a0549573904397629761732153219460a94092402130321095baa5b9a587a086a9b57385957380739163924390438672637260727142614270428532753270328271976140518231852154217321532143215021a960946021303210a587a0867385a78485738273807391639043867263726072714261427042753284328132703282714051853182315421732153214321502121303210 box21932_11_gram61_run0_eq (run_from_eq row21932Orientation.signs 32 16 0x40a990a6a096a9b5a0549573904397629761732153219460a94092402130321095baa5b9a587a086a9b57385957380739163924390438672637260727142614270428532753270328271976140518231852154217321532143215021a9609460 box21932_11_gram61_run32_eq (box21932_11_gram61_run64_eq))

def box21932_11_gram61 : Tree 12 := .close 80 0x40a990a6a096a9b5a0549573904397629761732153219460a94092402130321095baa5b9a587a086a9b57385957380739163924390438672637260727142614270428532753270328271976140518231852154217321532143215021a960946021303210a587a0867385a78485738273807391639043867263726072714261427042753284328132703282714051853182315421732153214321502121303210
private theorem box21932_11_gram61_checked : box21932_11_gram61.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram57_right = true :=
  Tree.checkToFrom_close_eq box21932_11_gram61_run (by decide +kernel)

def box21932_11_gram57 : Tree 12 := .split 6 0x946061726072764270424031 1 2 (95201045921563) box21932_11_gram58 box21932_11_gram61
private theorem box21932_11_gram57_checked : box21932_11_gram57.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram51_right = true :=
  Tree.checkToFrom_split_eq box21932_11_gram57_run box21932_11_gram57_left_eq box21932_11_gram57_right_eq box21932_11_gram58_checked box21932_11_gram61_checked

def box21932_11_gram51 : Tree 12 := .split 2 0x54314321 2 4 (-76181510317627) box21932_11_gram52 box21932_11_gram57
private theorem box21932_11_gram51_checked : box21932_11_gram51.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram43_right = true :=
  Tree.checkToFrom_split_eq box21932_11_gram51_run box21932_11_gram51_left_eq box21932_11_gram51_right_eq box21932_11_gram52_checked box21932_11_gram57_checked

def box21932_11_gram43 : Tree 12 := .split 29 0x81328271813282717532813271327032827182317321213032108132827182312130321021303210813282718231213032102130321021303210 2 4 (-86318618300132) box21932_11_gram44 box21932_11_gram51
theorem box21932_11_gram43_checked : box21932_11_gram43.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram17_right = true :=
  Tree.checkToFrom_split_eq box21932_11_gram43_run box21932_11_gram43_left_eq box21932_11_gram43_right_eq box21932_11_gram44_checked box21932_11_gram51_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
