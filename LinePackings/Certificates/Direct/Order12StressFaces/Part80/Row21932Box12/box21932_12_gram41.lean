module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box12.Bounds

/-! # Gram checks for row 21932 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram13_right.bind (run row21932Orientation.signs 29 0x73215021213032107532813270328271823173212130321081328271213032108132827121303210213032102130321082312130321021303210))).map Grid.toRows)
private def box21932_12_gram41_run0 : Option (Grid 12) := box21932_12_gram41_run0Rows.map Grid.ofRows
private theorem box21932_12_gram41_run0_eq : (box21932_12_gram13_right.bind (run row21932Orientation.signs 29 0x73215021213032107532813270328271823173212130321081328271213032108132827121303210213032102130321082312130321021303210)) = box21932_12_gram41_run0 := by decide +kernel

private theorem box21932_12_gram41_run : box21932_12_gram13_right.bind (run row21932Orientation.signs 29 0x73215021213032107532813270328271823173212130321081328271213032108132827121303210213032102130321082312130321021303210) = box21932_12_gram41_run0 :=
  box21932_12_gram41_run0_eq

private def box21932_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram41_run0 0 0 2 4 (-86522636882455) false).map Grid.toRows)
private def box21932_12_gram41_left : Option (Grid 12) := box21932_12_gram41_leftRows.map Grid.ofRows
private theorem box21932_12_gram41_left_eq : splitChild? row21932Orientation.signs box21932_12_gram41_run0 0 0 2 4 (-86522636882455) false = box21932_12_gram41_left := by decide +kernel

private def box21932_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram41_run0 0 0 2 4 (-86522636882455) true).map Grid.toRows)
private def box21932_12_gram41_right : Option (Grid 12) := box21932_12_gram41_rightRows.map Grid.ofRows
private theorem box21932_12_gram41_right_eq : splitChild? row21932Orientation.signs box21932_12_gram41_run0 0 0 2 4 (-86522636882455) true = box21932_12_gram41_right := by decide +kernel

private def box21932_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram41_left.bind (run row21932Orientation.signs 15 0xa0868672803282714031a674a274a7434372607276427042813282714321))).map Grid.toRows)
private def box21932_12_gram42_run0 : Option (Grid 12) := box21932_12_gram42_run0Rows.map Grid.ofRows
private theorem box21932_12_gram42_run0_eq : (box21932_12_gram41_left.bind (run row21932Orientation.signs 15 0xa0868672803282714031a674a274a7434372607276427042813282714321)) = box21932_12_gram42_run0 := by decide +kernel

private theorem box21932_12_gram42_run : box21932_12_gram41_left.bind (run row21932Orientation.signs 15 0xa0868672803282714031a674a274a7434372607276427042813282714321) = box21932_12_gram42_run0 :=
  box21932_12_gram42_run0_eq

private def box21932_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram42_run0 0 0 2 4 (-96511716115454) false).map Grid.toRows)
private def box21932_12_gram42_left : Option (Grid 12) := box21932_12_gram42_leftRows.map Grid.ofRows
private theorem box21932_12_gram42_left_eq : splitChild? row21932Orientation.signs box21932_12_gram42_run0 0 0 2 4 (-96511716115454) false = box21932_12_gram42_left := by decide +kernel

private def box21932_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram42_run0 0 0 2 4 (-96511716115454) true).map Grid.toRows)
private def box21932_12_gram42_right : Option (Grid 12) := box21932_12_gram42_rightRows.map Grid.ofRows
private theorem box21932_12_gram42_right_eq : splitChild? row21932Orientation.signs box21932_12_gram42_run0 0 0 2 4 (-96511716115454) true = box21932_12_gram42_right := by decide +kernel

private def box21932_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram42_left.bind (run row21932Orientation.signs 32 0x6421613063a9a9b595baa5b9a9b595739762a532a960921095baa5b9a9b595739143a04343a297624031a96097609460921095baa5b9a9b59573a2439143a04343a297627042a53253714031a96097609460921095baa9b571a49573a2439143a04343a297627042a532a132957153714031a960976094609260921071a4a2439143a04343a2607297627042a732a132403194609260a24343a26072a342a142a04270424031a674a274a24343a2637276424321a240))).map Grid.toRows)
private def box21932_12_gram43_run0 : Option (Grid 12) := box21932_12_gram43_run0Rows.map Grid.ofRows
private theorem box21932_12_gram43_run0_eq : (box21932_12_gram42_left.bind (run row21932Orientation.signs 32 0x6421613063a9a9b595baa5b9a9b595739762a532a960921095baa5b9a9b595739143a04343a297624031a96097609460921095baa5b9a9b59573a2439143a04343a297627042a53253714031a96097609460921095baa9b571a49573a2439143a04343a297627042a532a132957153714031a960976094609260921071a4a2439143a04343a2607297627042a732a132403194609260a24343a26072a342a142a04270424031a674a274a24343a2637276424321a240)) = box21932_12_gram43_run0 := by decide +kernel

private def box21932_12_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram43_run0.bind (run row21932Orientation.signs 32 0x6421613063a9a9b595baa5b9a9b595739762a532a960921095baa5b9a9b595739143a04343a297624031a96097609460921095baa5b9a9b59573a2439143a04343a297627042a53253714031a96097609460921095baa9b571a49573a2439143a04343a297627042a532a132957153714031a9609760))).map Grid.toRows)
private def box21932_12_gram43_run32 : Option (Grid 12) := box21932_12_gram43_run32Rows.map Grid.ofRows
private theorem box21932_12_gram43_run32_eq : (box21932_12_gram43_run0.bind (run row21932Orientation.signs 32 0x6421613063a9a9b595baa5b9a9b595739762a532a960921095baa5b9a9b595739143a04343a297624031a96097609460921095baa5b9a9b59573a2439143a04343a297627042a53253714031a96097609460921095baa9b571a49573a2439143a04343a297627042a532a132957153714031a9609760)) = box21932_12_gram43_run32 := by decide +kernel

private def box21932_12_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram43_run32.bind (run row21932Orientation.signs 27 0x6421613063a9a9b595baa5b9a9b595739762a532a960921095baa5b9a9b595739143a04343a297624031a96097609460921095baa5b9))).map Grid.toRows)
private def box21932_12_gram43_run64 : Option (Grid 12) := box21932_12_gram43_run64Rows.map Grid.ofRows
private theorem box21932_12_gram43_run64_eq : (box21932_12_gram43_run32.bind (run row21932Orientation.signs 27 0x6421613063a9a9b595baa5b9a9b595739762a532a960921095baa5b9a9b595739143a04343a297624031a96097609460921095baa5b9)) = box21932_12_gram43_run64 := by decide +kernel

private theorem box21932_12_gram43_run : box21932_12_gram42_left.bind (run row21932Orientation.signs 91 0x6421613063a9a9b595baa5b9a9b595739762a532a960921095baa5b9a9b595739143a04343a297624031a96097609460921095baa5b9a9b59573a2439143a04343a297627042a53253714031a96097609460921095baa9b571a49573a2439143a04343a297627042a532a132957153714031a960976094609260921071a4a2439143a04343a2607297627042a732a132403194609260a24343a26072a342a142a04270424031a674a274a24343a2637276424321a240) = box21932_12_gram43_run64 :=
  run_from_eq row21932Orientation.signs 32 59 0x6421613063a9a9b595baa5b9a9b595739762a532a960921095baa5b9a9b595739143a04343a297624031a96097609460921095baa5b9a9b59573a2439143a04343a297627042a53253714031a96097609460921095baa9b571a49573a2439143a04343a297627042a532a132957153714031a960976094609260921071a4a2439143a04343a2607297627042a732a132403194609260a24343a26072a342a142a04270424031a674a274a24343a2637276424321a240 box21932_12_gram43_run0_eq (run_from_eq row21932Orientation.signs 32 27 0x6421613063a9a9b595baa5b9a9b595739762a532a960921095baa5b9a9b595739143a04343a297624031a96097609460921095baa5b9a9b59573a2439143a04343a297627042a53253714031a96097609460921095baa9b571a49573a2439143a04343a297627042a532a132957153714031a9609760 box21932_12_gram43_run32_eq (box21932_12_gram43_run64_eq))

def box21932_12_gram43 : Tree 12 := .close 91 0x6421613063a9a9b595baa5b9a9b595739762a532a960921095baa5b9a9b595739143a04343a297624031a96097609460921095baa5b9a9b59573a2439143a04343a297627042a53253714031a96097609460921095baa9b571a49573a2439143a04343a297627042a532a132957153714031a960976094609260921071a4a2439143a04343a2607297627042a732a132403194609260a24343a26072a342a142a04270424031a674a274a24343a2637276424321a240
private theorem box21932_12_gram43_checked : box21932_12_gram43.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram42_left = true :=
  Tree.checkToFrom_close_eq box21932_12_gram43_run (by decide +kernel)

private def box21932_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram42_right.bind (run row21932Orientation.signs 11 0x976097646072a042704254329460a674a27443727642))).map Grid.toRows)
private def box21932_12_gram44_run0 : Option (Grid 12) := box21932_12_gram44_run0Rows.map Grid.ofRows
private theorem box21932_12_gram44_run0_eq : (box21932_12_gram42_right.bind (run row21932Orientation.signs 11 0x976097646072a042704254329460a674a27443727642)) = box21932_12_gram44_run0 := by decide +kernel

private theorem box21932_12_gram44_run : box21932_12_gram42_right.bind (run row21932Orientation.signs 11 0x976097646072a042704254329460a674a27443727642) = box21932_12_gram44_run0 :=
  box21932_12_gram44_run0_eq

private def box21932_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram44_run0 0 0 1 2 (95969622563708) false).map Grid.toRows)
private def box21932_12_gram44_left : Option (Grid 12) := box21932_12_gram44_leftRows.map Grid.ofRows
private theorem box21932_12_gram44_left_eq : splitChild? row21932Orientation.signs box21932_12_gram44_run0 0 0 1 2 (95969622563708) false = box21932_12_gram44_left := by decide +kernel

private def box21932_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram44_run0 0 0 1 2 (95969622563708) true).map Grid.toRows)
private def box21932_12_gram44_right : Option (Grid 12) := box21932_12_gram44_rightRows.map Grid.ofRows
private theorem box21932_12_gram44_right_eq : splitChild? row21932Orientation.signs box21932_12_gram44_run0 0 0 1 2 (95969622563708) true = box21932_12_gram44_right := by decide +kernel

private def box21932_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram44_left.bind (run row21932Orientation.signs 8 0x61727532813271328231732153213210))).map Grid.toRows)
private def box21932_12_gram45_run0 : Option (Grid 12) := box21932_12_gram45_run0Rows.map Grid.ofRows
private theorem box21932_12_gram45_run0_eq : (box21932_12_gram44_left.bind (run row21932Orientation.signs 8 0x61727532813271328231732153213210)) = box21932_12_gram45_run0 := by decide +kernel

private theorem box21932_12_gram45_run : box21932_12_gram44_left.bind (run row21932Orientation.signs 8 0x61727532813271328231732153213210) = box21932_12_gram45_run0 :=
  box21932_12_gram45_run0_eq

private def box21932_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram45_run0 0 0 2 4 (-91517176498955) false).map Grid.toRows)
private def box21932_12_gram45_left : Option (Grid 12) := box21932_12_gram45_leftRows.map Grid.ofRows
private theorem box21932_12_gram45_left_eq : splitChild? row21932Orientation.signs box21932_12_gram45_run0 0 0 2 4 (-91517176498955) false = box21932_12_gram45_left := by decide +kernel

private def box21932_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram45_run0 0 0 2 4 (-91517176498955) true).map Grid.toRows)
private def box21932_12_gram45_right : Option (Grid 12) := box21932_12_gram45_rightRows.map Grid.ofRows
private theorem box21932_12_gram45_right_eq : splitChild? row21932Orientation.signs box21932_12_gram45_run0 0 0 2 4 (-91517176498955) true = box21932_12_gram45_right := by decide +kernel

private def box21932_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram45_left.bind (run row21932Orientation.signs 29 0x6593659095baa5b9a9b59573a53295719761a960a086a674a2749163a243867265726372607276426542a34271426142a0427042803282714321))).map Grid.toRows)
private def box21932_12_gram46_run0 : Option (Grid 12) := box21932_12_gram46_run0Rows.map Grid.ofRows
private theorem box21932_12_gram46_run0_eq : (box21932_12_gram45_left.bind (run row21932Orientation.signs 29 0x6593659095baa5b9a9b59573a53295719761a960a086a674a2749163a243867265726372607276426542a34271426142a0427042803282714321)) = box21932_12_gram46_run0 := by decide +kernel

private theorem box21932_12_gram46_run : box21932_12_gram45_left.bind (run row21932Orientation.signs 29 0x6593659095baa5b9a9b59573a53295719761a960a086a674a2749163a243867265726372607276426542a34271426142a0427042803282714321) = box21932_12_gram46_run0 :=
  box21932_12_gram46_run0_eq

def box21932_12_gram46 : Tree 12 := .close 29 0x6593659095baa5b9a9b59573a53295719761a960a086a674a2749163a243867265726372607276426542a34271426142a0427042803282714321
private theorem box21932_12_gram46_checked : box21932_12_gram46.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram45_left = true :=
  Tree.checkToFrom_close_eq box21932_12_gram46_run (by decide +kernel)

private def box21932_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram45_right.bind (run row21932Orientation.signs 32 0x659395baa5b9a9b5a532a96095baa5b9a086a9b595736572a342a042a532867195719761a960a086a674a2749163a24386726372607276426542a342734271426142704280328271403154214321))).map Grid.toRows)
private def box21932_12_gram47_run0 : Option (Grid 12) := box21932_12_gram47_run0Rows.map Grid.ofRows
private theorem box21932_12_gram47_run0_eq : (box21932_12_gram45_right.bind (run row21932Orientation.signs 32 0x659395baa5b9a9b5a532a96095baa5b9a086a9b595736572a342a042a532867195719761a960a086a674a2749163a24386726372607276426542a342734271426142704280328271403154214321)) = box21932_12_gram47_run0 := by decide +kernel

private def box21932_12_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram47_run0.bind (run row21932Orientation.signs 7 0x659395baa5b9a9b5a532a96095ba))).map Grid.toRows)
private def box21932_12_gram47_run32 : Option (Grid 12) := box21932_12_gram47_run32Rows.map Grid.ofRows
private theorem box21932_12_gram47_run32_eq : (box21932_12_gram47_run0.bind (run row21932Orientation.signs 7 0x659395baa5b9a9b5a532a96095ba)) = box21932_12_gram47_run32 := by decide +kernel

private theorem box21932_12_gram47_run : box21932_12_gram45_right.bind (run row21932Orientation.signs 39 0x659395baa5b9a9b5a532a96095baa5b9a086a9b595736572a342a042a532867195719761a960a086a674a2749163a24386726372607276426542a342734271426142704280328271403154214321) = box21932_12_gram47_run32 :=
  run_from_eq row21932Orientation.signs 32 7 0x659395baa5b9a9b5a532a96095baa5b9a086a9b595736572a342a042a532867195719761a960a086a674a2749163a24386726372607276426542a342734271426142704280328271403154214321 box21932_12_gram47_run0_eq (box21932_12_gram47_run32_eq)

def box21932_12_gram47 : Tree 12 := .close 39 0x659395baa5b9a9b5a532a96095baa5b9a086a9b595736572a342a042a532867195719761a960a086a674a2749163a24386726372607276426542a342734271426142704280328271403154214321
private theorem box21932_12_gram47_checked : box21932_12_gram47.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram45_right = true :=
  Tree.checkToFrom_close_eq box21932_12_gram47_run (by decide +kernel)

def box21932_12_gram45 : Tree 12 := .split 8 0x61727532813271328231732153213210 2 4 (-91517176498955) box21932_12_gram46 box21932_12_gram47
private theorem box21932_12_gram45_checked : box21932_12_gram45.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram44_left = true :=
  Tree.checkToFrom_split_eq box21932_12_gram45_run box21932_12_gram45_left_eq box21932_12_gram45_right_eq box21932_12_gram46_checked box21932_12_gram47_checked

private def box21932_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram44_right.bind (run row21932Orientation.signs 32 0xa5b9a9b595739762a53275325371976173215321a9609260213092103210a5b9a086a9b57385a57395738073a9639163a2438672637261726072a34261427042853275327132703282718231403173215321432121303210))).map Grid.toRows)
private def box21932_12_gram48_run0 : Option (Grid 12) := box21932_12_gram48_run0Rows.map Grid.ofRows
private theorem box21932_12_gram48_run0_eq : (box21932_12_gram44_right.bind (run row21932Orientation.signs 32 0xa5b9a9b595739762a53275325371976173215321a9609260213092103210a5b9a086a9b57385a57395738073a9639163a2438672637261726072a34261427042853275327132703282718231403173215321432121303210)) = box21932_12_gram48_run0 := by decide +kernel

private def box21932_12_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram48_run0.bind (run row21932Orientation.signs 12 0xa5b9a9b595739762a53275325371976173215321a9609260))).map Grid.toRows)
private def box21932_12_gram48_run32 : Option (Grid 12) := box21932_12_gram48_run32Rows.map Grid.ofRows
private theorem box21932_12_gram48_run32_eq : (box21932_12_gram48_run0.bind (run row21932Orientation.signs 12 0xa5b9a9b595739762a53275325371976173215321a9609260)) = box21932_12_gram48_run32 := by decide +kernel

private theorem box21932_12_gram48_run : box21932_12_gram44_right.bind (run row21932Orientation.signs 44 0xa5b9a9b595739762a53275325371976173215321a9609260213092103210a5b9a086a9b57385a57395738073a9639163a2438672637261726072a34261427042853275327132703282718231403173215321432121303210) = box21932_12_gram48_run32 :=
  run_from_eq row21932Orientation.signs 32 12 0xa5b9a9b595739762a53275325371976173215321a9609260213092103210a5b9a086a9b57385a57395738073a9639163a2438672637261726072a34261427042853275327132703282718231403173215321432121303210 box21932_12_gram48_run0_eq (box21932_12_gram48_run32_eq)

def box21932_12_gram48 : Tree 12 := .close 44 0xa5b9a9b595739762a53275325371976173215321a9609260213092103210a5b9a086a9b57385a57395738073a9639163a2438672637261726072a34261427042853275327132703282718231403173215321432121303210
private theorem box21932_12_gram48_checked : box21932_12_gram48.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram44_right = true :=
  Tree.checkToFrom_close_eq box21932_12_gram48_run (by decide +kernel)

def box21932_12_gram44 : Tree 12 := .split 11 0x976097646072a042704254329460a674a27443727642 1 2 (95969622563708) box21932_12_gram45 box21932_12_gram48
private theorem box21932_12_gram44_checked : box21932_12_gram44.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram42_right = true :=
  Tree.checkToFrom_split_eq box21932_12_gram44_run box21932_12_gram44_left_eq box21932_12_gram44_right_eq box21932_12_gram45_checked box21932_12_gram48_checked

def box21932_12_gram42 : Tree 12 := .split 15 0xa0868672803282714031a674a274a7434372607276427042813282714321 2 4 (-96511716115454) box21932_12_gram43 box21932_12_gram44
private theorem box21932_12_gram42_checked : box21932_12_gram42.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram41_left = true :=
  Tree.checkToFrom_split_eq box21932_12_gram42_run box21932_12_gram42_left_eq box21932_12_gram42_right_eq box21932_12_gram43_checked box21932_12_gram44_checked

private def box21932_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram41_right.bind (run row21932Orientation.signs 4 0x5432813282714321))).map Grid.toRows)
private def box21932_12_gram49_run0 : Option (Grid 12) := box21932_12_gram49_run0Rows.map Grid.ofRows
private theorem box21932_12_gram49_run0_eq : (box21932_12_gram41_right.bind (run row21932Orientation.signs 4 0x5432813282714321)) = box21932_12_gram49_run0 := by decide +kernel

private theorem box21932_12_gram49_run : box21932_12_gram41_right.bind (run row21932Orientation.signs 4 0x5432813282714321) = box21932_12_gram49_run0 :=
  box21932_12_gram49_run0_eq

private def box21932_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram49_run0 0 0 2 4 (-76533557649456) false).map Grid.toRows)
private def box21932_12_gram49_left : Option (Grid 12) := box21932_12_gram49_leftRows.map Grid.ofRows
private theorem box21932_12_gram49_left_eq : splitChild? row21932Orientation.signs box21932_12_gram49_run0 0 0 2 4 (-76533557649456) false = box21932_12_gram49_left := by decide +kernel

private def box21932_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram49_run0 0 0 2 4 (-76533557649456) true).map Grid.toRows)
private def box21932_12_gram49_right : Option (Grid 12) := box21932_12_gram49_rightRows.map Grid.ofRows
private theorem box21932_12_gram49_right_eq : splitChild? row21932Orientation.signs box21932_12_gram49_run0 0 0 2 4 (-76533557649456) true = box21932_12_gram49_right := by decide +kernel

private def box21932_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram49_left.bind (run row21932Orientation.signs 1 0x7642))).map Grid.toRows)
private def box21932_12_gram50_run0 : Option (Grid 12) := box21932_12_gram50_run0Rows.map Grid.ofRows
private theorem box21932_12_gram50_run0_eq : (box21932_12_gram49_left.bind (run row21932Orientation.signs 1 0x7642)) = box21932_12_gram50_run0 := by decide +kernel

private theorem box21932_12_gram50_run : box21932_12_gram49_left.bind (run row21932Orientation.signs 1 0x7642) = box21932_12_gram50_run0 :=
  box21932_12_gram50_run0_eq

private def box21932_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram50_run0 0 0 1 2 (95969622563708) false).map Grid.toRows)
private def box21932_12_gram50_left : Option (Grid 12) := box21932_12_gram50_leftRows.map Grid.ofRows
private theorem box21932_12_gram50_left_eq : splitChild? row21932Orientation.signs box21932_12_gram50_run0 0 0 1 2 (95969622563708) false = box21932_12_gram50_left := by decide +kernel

private def box21932_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram50_run0 0 0 1 2 (95969622563708) true).map Grid.toRows)
private def box21932_12_gram50_right : Option (Grid 12) := box21932_12_gram50_rightRows.map Grid.ofRows
private theorem box21932_12_gram50_right_eq : splitChild? row21932Orientation.signs box21932_12_gram50_run0 0 0 1 2 (95969622563708) true = box21932_12_gram50_right := by decide +kernel

private def box21932_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram50_left.bind (run row21932Orientation.signs 6 0x617271428132732153213210))).map Grid.toRows)
private def box21932_12_gram51_run0 : Option (Grid 12) := box21932_12_gram51_run0Rows.map Grid.ofRows
private theorem box21932_12_gram51_run0_eq : (box21932_12_gram50_left.bind (run row21932Orientation.signs 6 0x617271428132732153213210)) = box21932_12_gram51_run0 := by decide +kernel

private theorem box21932_12_gram51_run : box21932_12_gram50_left.bind (run row21932Orientation.signs 6 0x617271428132732153213210) = box21932_12_gram51_run0 :=
  box21932_12_gram51_run0_eq

private def box21932_12_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram51_run0 0 0 2 4 (-81528097265956) false).map Grid.toRows)
private def box21932_12_gram51_left : Option (Grid 12) := box21932_12_gram51_leftRows.map Grid.ofRows
private theorem box21932_12_gram51_left_eq : splitChild? row21932Orientation.signs box21932_12_gram51_run0 0 0 2 4 (-81528097265956) false = box21932_12_gram51_left := by decide +kernel

private def box21932_12_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram51_run0 0 0 2 4 (-81528097265956) true).map Grid.toRows)
private def box21932_12_gram51_right : Option (Grid 12) := box21932_12_gram51_rightRows.map Grid.ofRows
private theorem box21932_12_gram51_right_eq : splitChild? row21932Orientation.signs box21932_12_gram51_run0 0 0 2 4 (-81528097265956) true = box21932_12_gram51_right := by decide +kernel

private def box21932_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram51_left.bind (run row21932Orientation.signs 31 0xa960a587a086813280328671857182718132827194609043a0428132827197619460a674a2749163a7438672637260727642734271426142704240314321))).map Grid.toRows)
private def box21932_12_gram52_run0 : Option (Grid 12) := box21932_12_gram52_run0Rows.map Grid.ofRows
private theorem box21932_12_gram52_run0_eq : (box21932_12_gram51_left.bind (run row21932Orientation.signs 31 0xa960a587a086813280328671857182718132827194609043a0428132827197619460a674a2749163a7438672637260727642734271426142704240314321)) = box21932_12_gram52_run0 := by decide +kernel

private theorem box21932_12_gram52_run : box21932_12_gram51_left.bind (run row21932Orientation.signs 31 0xa960a587a086813280328671857182718132827194609043a0428132827197619460a674a2749163a7438672637260727642734271426142704240314321) = box21932_12_gram52_run0 :=
  box21932_12_gram52_run0_eq

private def box21932_12_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram52_run0 0 0 1 2 (91028912544397) false).map Grid.toRows)
private def box21932_12_gram52_left : Option (Grid 12) := box21932_12_gram52_leftRows.map Grid.ofRows
private theorem box21932_12_gram52_left_eq : splitChild? row21932Orientation.signs box21932_12_gram52_run0 0 0 1 2 (91028912544397) false = box21932_12_gram52_left := by decide +kernel

private def box21932_12_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram52_run0 0 0 1 2 (91028912544397) true).map Grid.toRows)
private def box21932_12_gram52_right : Option (Grid 12) := box21932_12_gram52_rightRows.map Grid.ofRows
private theorem box21932_12_gram52_right_eq : splitChild? row21932Orientation.signs box21932_12_gram52_run0 0 0 1 2 (91028912544397) true = box21932_12_gram52_right := by decide +kernel

private def box21932_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram52_left.bind (run row21932Orientation.signs 23 0xa096a9b5a0549543946095baa5b9a587a9b595739543904373428532753285315421732153214321502140213210))).map Grid.toRows)
private def box21932_12_gram53_run0 : Option (Grid 12) := box21932_12_gram53_run0Rows.map Grid.ofRows
private theorem box21932_12_gram53_run0_eq : (box21932_12_gram52_left.bind (run row21932Orientation.signs 23 0xa096a9b5a0549543946095baa5b9a587a9b595739543904373428532753285315421732153214321502140213210)) = box21932_12_gram53_run0 := by decide +kernel

private theorem box21932_12_gram53_run : box21932_12_gram52_left.bind (run row21932Orientation.signs 23 0xa096a9b5a0549543946095baa5b9a587a9b595739543904373428532753285315421732153214321502140213210) = box21932_12_gram53_run0 :=
  box21932_12_gram53_run0_eq

def box21932_12_gram53 : Tree 12 := .close 23 0xa096a9b5a0549543946095baa5b9a587a9b595739543904373428532753285315421732153214321502140213210
private theorem box21932_12_gram53_checked : box21932_12_gram53.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram52_left = true :=
  Tree.checkToFrom_close_eq box21932_12_gram53_run (by decide +kernel)

private def box21932_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram52_right.bind (run row21932Orientation.signs 29 0x956465939573975394536372976195baa5b9a587a9b5a57495739543914365427342714261428532753282718531823154217321532143213210))).map Grid.toRows)
private def box21932_12_gram54_run0 : Option (Grid 12) := box21932_12_gram54_run0Rows.map Grid.ofRows
private theorem box21932_12_gram54_run0_eq : (box21932_12_gram52_right.bind (run row21932Orientation.signs 29 0x956465939573975394536372976195baa5b9a587a9b5a57495739543914365427342714261428532753282718531823154217321532143213210)) = box21932_12_gram54_run0 := by decide +kernel

private theorem box21932_12_gram54_run : box21932_12_gram52_right.bind (run row21932Orientation.signs 29 0x956465939573975394536372976195baa5b9a587a9b5a57495739543914365427342714261428532753282718531823154217321532143213210) = box21932_12_gram54_run0 :=
  box21932_12_gram54_run0_eq

def box21932_12_gram54 : Tree 12 := .close 29 0x956465939573975394536372976195baa5b9a587a9b5a57495739543914365427342714261428532753282718531823154217321532143213210
private theorem box21932_12_gram54_checked : box21932_12_gram54.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram52_right = true :=
  Tree.checkToFrom_close_eq box21932_12_gram54_run (by decide +kernel)

def box21932_12_gram52 : Tree 12 := .split 31 0xa960a587a086813280328671857182718132827194609043a0428132827197619460a674a2749163a7438672637260727642734271426142704240314321 1 2 (91028912544397) box21932_12_gram53 box21932_12_gram54
private theorem box21932_12_gram52_checked : box21932_12_gram52.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram51_left = true :=
  Tree.checkToFrom_split_eq box21932_12_gram52_run box21932_12_gram52_left_eq box21932_12_gram52_right_eq box21932_12_gram53_checked box21932_12_gram54_checked

private def box21932_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram51_right.bind (run row21932Orientation.signs 32 0xa960a587a0868132803286718571827181328271813282719460a6749043a042753281329460a784a27486726072764273427142614270428432827140314321))).map Grid.toRows)
private def box21932_12_gram55_run0 : Option (Grid 12) := box21932_12_gram55_run0Rows.map Grid.ofRows
private theorem box21932_12_gram55_run0_eq : (box21932_12_gram51_right.bind (run row21932Orientation.signs 32 0xa960a587a0868132803286718571827181328271813282719460a6749043a042753281329460a784a27486726072764273427142614270428432827140314321)) = box21932_12_gram55_run0 := by decide +kernel

private theorem box21932_12_gram55_run : box21932_12_gram51_right.bind (run row21932Orientation.signs 32 0xa960a587a0868132803286718571827181328271813282719460a6749043a042753281329460a784a27486726072764273427142614270428432827140314321) = box21932_12_gram55_run0 :=
  box21932_12_gram55_run0_eq

private def box21932_12_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram55_run0 0 0 1 2 (91028912544397) false).map Grid.toRows)
private def box21932_12_gram55_left : Option (Grid 12) := box21932_12_gram55_leftRows.map Grid.ofRows
private theorem box21932_12_gram55_left_eq : splitChild? row21932Orientation.signs box21932_12_gram55_run0 0 0 1 2 (91028912544397) false = box21932_12_gram55_left := by decide +kernel

private def box21932_12_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram55_run0 0 0 1 2 (91028912544397) true).map Grid.toRows)
private def box21932_12_gram55_right : Option (Grid 12) := box21932_12_gram55_rightRows.map Grid.ofRows
private theorem box21932_12_gram55_right_eq : splitChild? row21932Orientation.signs box21932_12_gram55_run0 0 0 1 2 (91028912544397) true = box21932_12_gram55_right := by decide +kernel

private def box21932_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram55_left.bind (run row21932Orientation.signs 28 0xa396a9b5a974a674a754a354954397629460924095baa5b9a587a9b595439043637260727042853275328271542173215321432140213210))).map Grid.toRows)
private def box21932_12_gram56_run0 : Option (Grid 12) := box21932_12_gram56_run0Rows.map Grid.ofRows
private theorem box21932_12_gram56_run0_eq : (box21932_12_gram55_left.bind (run row21932Orientation.signs 28 0xa396a9b5a974a674a754a354954397629460924095baa5b9a587a9b595439043637260727042853275328271542173215321432140213210)) = box21932_12_gram56_run0 := by decide +kernel

private theorem box21932_12_gram56_run : box21932_12_gram55_left.bind (run row21932Orientation.signs 28 0xa396a9b5a974a674a754a354954397629460924095baa5b9a587a9b595439043637260727042853275328271542173215321432140213210) = box21932_12_gram56_run0 :=
  box21932_12_gram56_run0_eq

def box21932_12_gram56 : Tree 12 := .close 28 0xa396a9b5a974a674a754a354954397629460924095baa5b9a587a9b595439043637260727042853275328271542173215321432140213210
private theorem box21932_12_gram56_checked : box21932_12_gram56.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram55_left = true :=
  Tree.checkToFrom_close_eq box21932_12_gram56_run (by decide +kernel)

private def box21932_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram55_right.bind (run row21932Orientation.signs 18 0xa096a9b5a05495baa5b9a587a9b595439043753240518531542173215321432150213210))).map Grid.toRows)
private def box21932_12_gram57_run0 : Option (Grid 12) := box21932_12_gram57_run0Rows.map Grid.ofRows
private theorem box21932_12_gram57_run0_eq : (box21932_12_gram55_right.bind (run row21932Orientation.signs 18 0xa096a9b5a05495baa5b9a587a9b595439043753240518531542173215321432150213210)) = box21932_12_gram57_run0 := by decide +kernel

private theorem box21932_12_gram57_run : box21932_12_gram55_right.bind (run row21932Orientation.signs 18 0xa096a9b5a05495baa5b9a587a9b595439043753240518531542173215321432150213210) = box21932_12_gram57_run0 :=
  box21932_12_gram57_run0_eq

def box21932_12_gram57 : Tree 12 := .close 18 0xa096a9b5a05495baa5b9a587a9b595439043753240518531542173215321432150213210
private theorem box21932_12_gram57_checked : box21932_12_gram57.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram55_right = true :=
  Tree.checkToFrom_close_eq box21932_12_gram57_run (by decide +kernel)

def box21932_12_gram55 : Tree 12 := .split 32 0xa960a587a0868132803286718571827181328271813282719460a6749043a042753281329460a784a27486726072764273427142614270428432827140314321 1 2 (91028912544397) box21932_12_gram56 box21932_12_gram57
private theorem box21932_12_gram55_checked : box21932_12_gram55.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram51_right = true :=
  Tree.checkToFrom_split_eq box21932_12_gram55_run box21932_12_gram55_left_eq box21932_12_gram55_right_eq box21932_12_gram56_checked box21932_12_gram57_checked

def box21932_12_gram51 : Tree 12 := .split 6 0x617271428132732153213210 2 4 (-81528097265956) box21932_12_gram52 box21932_12_gram55
private theorem box21932_12_gram51_checked : box21932_12_gram51.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram50_left = true :=
  Tree.checkToFrom_split_eq box21932_12_gram51_run box21932_12_gram51_left_eq box21932_12_gram51_right_eq box21932_12_gram52_checked box21932_12_gram55_checked

private def box21932_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram50_right.bind (run row21932Orientation.signs 32 0xa396a9b5a34295baa5b9a587a287a9b59573857153719761852173215321a96021303210a587a0867385a78491638672847263726072614270428532753281327132703253718271823140318521732153214321802121303210738582736172813271328271853182317321532121303210))).map Grid.toRows)
private def box21932_12_gram58_run0 : Option (Grid 12) := box21932_12_gram58_run0Rows.map Grid.ofRows
private theorem box21932_12_gram58_run0_eq : (box21932_12_gram50_right.bind (run row21932Orientation.signs 32 0xa396a9b5a34295baa5b9a587a287a9b59573857153719761852173215321a96021303210a587a0867385a78491638672847263726072614270428532753281327132703253718271823140318521732153214321802121303210738582736172813271328271853182317321532121303210)) = box21932_12_gram58_run0 := by decide +kernel

private def box21932_12_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram58_run0.bind (run row21932Orientation.signs 25 0xa396a9b5a34295baa5b9a587a287a9b59573857153719761852173215321a96021303210a587a0867385a784916386728472))).map Grid.toRows)
private def box21932_12_gram58_run32 : Option (Grid 12) := box21932_12_gram58_run32Rows.map Grid.ofRows
private theorem box21932_12_gram58_run32_eq : (box21932_12_gram58_run0.bind (run row21932Orientation.signs 25 0xa396a9b5a34295baa5b9a587a287a9b59573857153719761852173215321a96021303210a587a0867385a784916386728472)) = box21932_12_gram58_run32 := by decide +kernel

private theorem box21932_12_gram58_run : box21932_12_gram50_right.bind (run row21932Orientation.signs 57 0xa396a9b5a34295baa5b9a587a287a9b59573857153719761852173215321a96021303210a587a0867385a78491638672847263726072614270428532753281327132703253718271823140318521732153214321802121303210738582736172813271328271853182317321532121303210) = box21932_12_gram58_run32 :=
  run_from_eq row21932Orientation.signs 32 25 0xa396a9b5a34295baa5b9a587a287a9b59573857153719761852173215321a96021303210a587a0867385a78491638672847263726072614270428532753281327132703253718271823140318521732153214321802121303210738582736172813271328271853182317321532121303210 box21932_12_gram58_run0_eq (box21932_12_gram58_run32_eq)

def box21932_12_gram58 : Tree 12 := .close 57 0xa396a9b5a34295baa5b9a587a287a9b59573857153719761852173215321a96021303210a587a0867385a78491638672847263726072614270428532753281327132703253718271823140318521732153214321802121303210738582736172813271328271853182317321532121303210
private theorem box21932_12_gram58_checked : box21932_12_gram58.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram50_right = true :=
  Tree.checkToFrom_close_eq box21932_12_gram58_run (by decide +kernel)

def box21932_12_gram50 : Tree 12 := .split 1 0x7642 1 2 (95969622563708) box21932_12_gram51 box21932_12_gram58
private theorem box21932_12_gram50_checked : box21932_12_gram50.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram49_left = true :=
  Tree.checkToFrom_split_eq box21932_12_gram50_run box21932_12_gram50_left_eq box21932_12_gram50_right_eq box21932_12_gram51_checked box21932_12_gram58_checked

private def box21932_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram49_right.bind (run row21932Orientation.signs 10 0x9460a264a0646172607276427142704240515421))).map Grid.toRows)
private def box21932_12_gram59_run0 : Option (Grid 12) := box21932_12_gram59_run0Rows.map Grid.ofRows
private theorem box21932_12_gram59_run0_eq : (box21932_12_gram49_right.bind (run row21932Orientation.signs 10 0x9460a264a0646172607276427142704240515421)) = box21932_12_gram59_run0 := by decide +kernel

private theorem box21932_12_gram59_run : box21932_12_gram49_right.bind (run row21932Orientation.signs 10 0x9460a264a0646172607276427142704240515421) = box21932_12_gram59_run0 :=
  box21932_12_gram59_run0_eq

private def box21932_12_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram59_run0 0 0 1 2 (95969622563708) false).map Grid.toRows)
private def box21932_12_gram59_left : Option (Grid 12) := box21932_12_gram59_leftRows.map Grid.ofRows
private theorem box21932_12_gram59_left_eq : splitChild? row21932Orientation.signs box21932_12_gram59_run0 0 0 1 2 (95969622563708) false = box21932_12_gram59_left := by decide +kernel

private def box21932_12_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram59_run0 0 0 1 2 (95969622563708) true).map Grid.toRows)
private def box21932_12_gram59_right : Option (Grid 12) := box21932_12_gram59_rightRows.map Grid.ofRows
private theorem box21932_12_gram59_right_eq : splitChild? row21932Orientation.signs box21932_12_gram59_run0 0 0 1 2 (95969622563708) true = box21932_12_gram59_right := by decide +kernel

private def box21932_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram59_left.bind (run row21932Orientation.signs 18 0x813282718132827194608132827160727042753281324051823154217321532150213210))).map Grid.toRows)
private def box21932_12_gram60_run0 : Option (Grid 12) := box21932_12_gram60_run0Rows.map Grid.ofRows
private theorem box21932_12_gram60_run0_eq : (box21932_12_gram59_left.bind (run row21932Orientation.signs 18 0x813282718132827194608132827160727042753281324051823154217321532150213210)) = box21932_12_gram60_run0 := by decide +kernel

private theorem box21932_12_gram60_run : box21932_12_gram59_left.bind (run row21932Orientation.signs 18 0x813282718132827194608132827160727042753281324051823154217321532150213210) = box21932_12_gram60_run0 :=
  box21932_12_gram60_run0_eq

private def box21932_12_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram60_run0 0 0 2 4 (-71539018032956) false).map Grid.toRows)
private def box21932_12_gram60_left : Option (Grid 12) := box21932_12_gram60_leftRows.map Grid.ofRows
private theorem box21932_12_gram60_left_eq : splitChild? row21932Orientation.signs box21932_12_gram60_run0 0 0 2 4 (-71539018032956) false = box21932_12_gram60_left := by decide +kernel

private def box21932_12_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram60_run0 0 0 2 4 (-71539018032956) true).map Grid.toRows)
private def box21932_12_gram60_right : Option (Grid 12) := box21932_12_gram60_rightRows.map Grid.ofRows
private theorem box21932_12_gram60_right_eq : splitChild? row21932Orientation.signs box21932_12_gram60_run0 0 0 2 4 (-71539018032956) true = box21932_12_gram60_right := by decide +kernel

private def box21932_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram60_left.bind (run row21932Orientation.signs 32 0xa950a94095baa5b9a587a096a9b5a0548571a960a64095baa5b9a9b5a054a94095baa5b9a086a9b5a05481328671a94095baa5b9a587a9b5a05485718271a940a5b9a587a086a9b59543813280328671857182719460a940a587a086a78490437532843281328032867185718271946090438672607276427342714261427042405154214321))).map Grid.toRows)
private def box21932_12_gram61_run0 : Option (Grid 12) := box21932_12_gram61_run0Rows.map Grid.ofRows
private theorem box21932_12_gram61_run0_eq : (box21932_12_gram60_left.bind (run row21932Orientation.signs 32 0xa950a94095baa5b9a587a096a9b5a0548571a960a64095baa5b9a9b5a054a94095baa5b9a086a9b5a05481328671a94095baa5b9a587a9b5a05485718271a940a5b9a587a086a9b59543813280328671857182719460a940a587a086a78490437532843281328032867185718271946090438672607276427342714261427042405154214321)) = box21932_12_gram61_run0 := by decide +kernel

private def box21932_12_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram61_run0.bind (run row21932Orientation.signs 32 0xa950a94095baa5b9a587a096a9b5a0548571a960a64095baa5b9a9b5a054a94095baa5b9a086a9b5a05481328671a94095baa5b9a587a9b5a05485718271a940a5b9a587a086))).map Grid.toRows)
private def box21932_12_gram61_run32 : Option (Grid 12) := box21932_12_gram61_run32Rows.map Grid.ofRows
private theorem box21932_12_gram61_run32_eq : (box21932_12_gram61_run0.bind (run row21932Orientation.signs 32 0xa950a94095baa5b9a587a096a9b5a0548571a960a64095baa5b9a9b5a054a94095baa5b9a086a9b5a05481328671a94095baa5b9a587a9b5a05485718271a940a5b9a587a086)) = box21932_12_gram61_run32 := by decide +kernel

private def box21932_12_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram61_run32.bind (run row21932Orientation.signs 3 0xa950a94095ba))).map Grid.toRows)
private def box21932_12_gram61_run64 : Option (Grid 12) := box21932_12_gram61_run64Rows.map Grid.ofRows
private theorem box21932_12_gram61_run64_eq : (box21932_12_gram61_run32.bind (run row21932Orientation.signs 3 0xa950a94095ba)) = box21932_12_gram61_run64 := by decide +kernel

private theorem box21932_12_gram61_run : box21932_12_gram60_left.bind (run row21932Orientation.signs 67 0xa950a94095baa5b9a587a096a9b5a0548571a960a64095baa5b9a9b5a054a94095baa5b9a086a9b5a05481328671a94095baa5b9a587a9b5a05485718271a940a5b9a587a086a9b59543813280328671857182719460a940a587a086a78490437532843281328032867185718271946090438672607276427342714261427042405154214321) = box21932_12_gram61_run64 :=
  run_from_eq row21932Orientation.signs 32 35 0xa950a94095baa5b9a587a096a9b5a0548571a960a64095baa5b9a9b5a054a94095baa5b9a086a9b5a05481328671a94095baa5b9a587a9b5a05485718271a940a5b9a587a086a9b59543813280328671857182719460a940a587a086a78490437532843281328032867185718271946090438672607276427342714261427042405154214321 box21932_12_gram61_run0_eq (run_from_eq row21932Orientation.signs 32 3 0xa950a94095baa5b9a587a096a9b5a0548571a960a64095baa5b9a9b5a054a94095baa5b9a086a9b5a05481328671a94095baa5b9a587a9b5a05485718271a940a5b9a587a086 box21932_12_gram61_run32_eq (box21932_12_gram61_run64_eq))

def box21932_12_gram61 : Tree 12 := .close 67 0xa950a94095baa5b9a587a096a9b5a0548571a960a64095baa5b9a9b5a054a94095baa5b9a086a9b5a05481328671a94095baa5b9a587a9b5a05485718271a940a5b9a587a086a9b59543813280328671857182719460a940a587a086a78490437532843281328032867185718271946090438672607276427342714261427042405154214321
private theorem box21932_12_gram61_checked : box21932_12_gram61.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram60_left = true :=
  Tree.checkToFrom_close_eq box21932_12_gram61_run (by decide +kernel)

private def box21932_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram60_right.bind (run row21932Orientation.signs 3 0x764242767642))).map Grid.toRows)
private def box21932_12_gram62_run0 : Option (Grid 12) := box21932_12_gram62_run0Rows.map Grid.ofRows
private theorem box21932_12_gram62_run0_eq : (box21932_12_gram60_right.bind (run row21932Orientation.signs 3 0x764242767642)) = box21932_12_gram62_run0 := by decide +kernel

private theorem box21932_12_gram62_run : box21932_12_gram60_right.bind (run row21932Orientation.signs 3 0x764242767642) = box21932_12_gram62_run0 :=
  box21932_12_gram62_run0_eq

def box21932_12_gram62 : Tree 12 := .close 3 0x764242767642
private theorem box21932_12_gram62_checked : box21932_12_gram62.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram60_right = true :=
  Tree.checkToFrom_close_eq box21932_12_gram62_run (by decide +kernel)

def box21932_12_gram60 : Tree 12 := .split 18 0x813282718132827194608132827160727042753281324051823154217321532150213210 2 4 (-71539018032956) box21932_12_gram61 box21932_12_gram62
private theorem box21932_12_gram60_checked : box21932_12_gram60.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram59_left = true :=
  Tree.checkToFrom_split_eq box21932_12_gram60_run box21932_12_gram60_left_eq box21932_12_gram60_right_eq box21932_12_gram61_checked box21932_12_gram62_checked

private def box21932_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram59_right.bind (run row21932Orientation.signs 32 0x30a8a396a096a9b5a674a754957390436372607275327032537197618031542173215321432194602130321095baa5b9a587a9b573859573916363726072a342614270428532753281327132537182719761405182318521542173215321a96021303210a587a08673858573827380739163a743904386726372607271426142704275328132703282714051853182315421732153214321502121303210))).map Grid.toRows)
private def box21932_12_gram63_run0 : Option (Grid 12) := box21932_12_gram63_run0Rows.map Grid.ofRows
private theorem box21932_12_gram63_run0_eq : (box21932_12_gram59_right.bind (run row21932Orientation.signs 32 0x30a8a396a096a9b5a674a754957390436372607275327032537197618031542173215321432194602130321095baa5b9a587a9b573859573916363726072a342614270428532753281327132537182719761405182318521542173215321a96021303210a587a08673858573827380739163a743904386726372607271426142704275328132703282714051853182315421732153214321502121303210)) = box21932_12_gram63_run0 := by decide +kernel

private def box21932_12_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram63_run0.bind (run row21932Orientation.signs 32 0x30a8a396a096a9b5a674a754957390436372607275327032537197618031542173215321432194602130321095baa5b9a587a9b573859573916363726072a342614270428532753281327132537182719761405182318521542173215321))).map Grid.toRows)
private def box21932_12_gram63_run32 : Option (Grid 12) := box21932_12_gram63_run32Rows.map Grid.ofRows
private theorem box21932_12_gram63_run32_eq : (box21932_12_gram63_run0.bind (run row21932Orientation.signs 32 0x30a8a396a096a9b5a674a754957390436372607275327032537197618031542173215321432194602130321095baa5b9a587a9b573859573916363726072a342614270428532753281327132537182719761405182318521542173215321)) = box21932_12_gram63_run32 := by decide +kernel

private def box21932_12_gram63_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram63_run32.bind (run row21932Orientation.signs 15 0x30a8a396a096a9b5a674a754957390436372607275327032537197618031))).map Grid.toRows)
private def box21932_12_gram63_run64 : Option (Grid 12) := box21932_12_gram63_run64Rows.map Grid.ofRows
private theorem box21932_12_gram63_run64_eq : (box21932_12_gram63_run32.bind (run row21932Orientation.signs 15 0x30a8a396a096a9b5a674a754957390436372607275327032537197618031)) = box21932_12_gram63_run64 := by decide +kernel

private theorem box21932_12_gram63_run : box21932_12_gram59_right.bind (run row21932Orientation.signs 79 0x30a8a396a096a9b5a674a754957390436372607275327032537197618031542173215321432194602130321095baa5b9a587a9b573859573916363726072a342614270428532753281327132537182719761405182318521542173215321a96021303210a587a08673858573827380739163a743904386726372607271426142704275328132703282714051853182315421732153214321502121303210) = box21932_12_gram63_run64 :=
  run_from_eq row21932Orientation.signs 32 47 0x30a8a396a096a9b5a674a754957390436372607275327032537197618031542173215321432194602130321095baa5b9a587a9b573859573916363726072a342614270428532753281327132537182719761405182318521542173215321a96021303210a587a08673858573827380739163a743904386726372607271426142704275328132703282714051853182315421732153214321502121303210 box21932_12_gram63_run0_eq (run_from_eq row21932Orientation.signs 32 15 0x30a8a396a096a9b5a674a754957390436372607275327032537197618031542173215321432194602130321095baa5b9a587a9b573859573916363726072a342614270428532753281327132537182719761405182318521542173215321 box21932_12_gram63_run32_eq (box21932_12_gram63_run64_eq))

def box21932_12_gram63 : Tree 12 := .close 79 0x30a8a396a096a9b5a674a754957390436372607275327032537197618031542173215321432194602130321095baa5b9a587a9b573859573916363726072a342614270428532753281327132537182719761405182318521542173215321a96021303210a587a08673858573827380739163a743904386726372607271426142704275328132703282714051853182315421732153214321502121303210
private theorem box21932_12_gram63_checked : box21932_12_gram63.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram59_right = true :=
  Tree.checkToFrom_close_eq box21932_12_gram63_run (by decide +kernel)

def box21932_12_gram59 : Tree 12 := .split 10 0x9460a264a0646172607276427142704240515421 1 2 (95969622563708) box21932_12_gram60 box21932_12_gram63
private theorem box21932_12_gram59_checked : box21932_12_gram59.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram49_right = true :=
  Tree.checkToFrom_split_eq box21932_12_gram59_run box21932_12_gram59_left_eq box21932_12_gram59_right_eq box21932_12_gram60_checked box21932_12_gram63_checked

def box21932_12_gram49 : Tree 12 := .split 4 0x5432813282714321 2 4 (-76533557649456) box21932_12_gram50 box21932_12_gram59
private theorem box21932_12_gram49_checked : box21932_12_gram49.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram41_right = true :=
  Tree.checkToFrom_split_eq box21932_12_gram49_run box21932_12_gram49_left_eq box21932_12_gram49_right_eq box21932_12_gram50_checked box21932_12_gram59_checked

def box21932_12_gram41 : Tree 12 := .split 29 0x73215021213032107532813270328271823173212130321081328271213032108132827121303210213032102130321082312130321021303210 2 4 (-86522636882455) box21932_12_gram42 box21932_12_gram49
theorem box21932_12_gram41_checked : box21932_12_gram41.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box21932_12_gram41_run box21932_12_gram41_left_eq box21932_12_gram41_right_eq box21932_12_gram42_checked box21932_12_gram49_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
