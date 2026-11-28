module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box15.Bounds

/-! # Gram checks for row 21932 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram15_right.bind (run row21932Orientation.signs 9 0x823121303210213032102130321021303210))).map Grid.toRows)
private def box21932_15_gram49_run0 : Option (Grid 12) := box21932_15_gram49_run0Rows.map Grid.ofRows
private theorem box21932_15_gram49_run0_eq : (box21932_15_gram15_right.bind (run row21932Orientation.signs 9 0x823121303210213032102130321021303210)) = box21932_15_gram49_run0 := by decide +kernel

private theorem box21932_15_gram49_run : box21932_15_gram15_right.bind (run row21932Orientation.signs 9 0x823121303210213032102130321021303210) = box21932_15_gram49_run0 :=
  box21932_15_gram49_run0_eq

private def box21932_15_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram49_run0 0 0 2 4 (-86816903154739) false).map Grid.toRows)
private def box21932_15_gram49_left : Option (Grid 12) := box21932_15_gram49_leftRows.map Grid.ofRows
private theorem box21932_15_gram49_left_eq : splitChild? row21932Orientation.signs box21932_15_gram49_run0 0 0 2 4 (-86816903154739) false = box21932_15_gram49_left := by decide +kernel

private def box21932_15_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram49_run0 0 0 2 4 (-86816903154739) true).map Grid.toRows)
private def box21932_15_gram49_right : Option (Grid 12) := box21932_15_gram49_rightRows.map Grid.ofRows
private theorem box21932_15_gram49_right_eq : splitChild? row21932Orientation.signs box21932_15_gram49_run0 0 0 2 4 (-86816903154739) true = box21932_15_gram49_right := by decide +kernel

private def box21932_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram49_left.bind (run row21932Orientation.signs 5 0x9460a274a74343724321))).map Grid.toRows)
private def box21932_15_gram50_run0 : Option (Grid 12) := box21932_15_gram50_run0Rows.map Grid.ofRows
private theorem box21932_15_gram50_run0_eq : (box21932_15_gram49_left.bind (run row21932Orientation.signs 5 0x9460a274a74343724321)) = box21932_15_gram50_run0 := by decide +kernel

private theorem box21932_15_gram50_run : box21932_15_gram49_left.bind (run row21932Orientation.signs 5 0x9460a274a74343724321) = box21932_15_gram50_run0 :=
  box21932_15_gram50_run0_eq

private def box21932_15_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram50_run0 0 0 1 2 (98301942399767) false).map Grid.toRows)
private def box21932_15_gram50_left : Option (Grid 12) := box21932_15_gram50_leftRows.map Grid.ofRows
private theorem box21932_15_gram50_left_eq : splitChild? row21932Orientation.signs box21932_15_gram50_run0 0 0 1 2 (98301942399767) false = box21932_15_gram50_left := by decide +kernel

private def box21932_15_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram50_run0 0 0 1 2 (98301942399767) true).map Grid.toRows)
private def box21932_15_gram50_right : Option (Grid 12) := box21932_15_gram50_rightRows.map Grid.ofRows
private theorem box21932_15_gram50_right_eq : splitChild? row21932Orientation.signs box21932_15_gram50_run0 0 0 1 2 (98301942399767) true = box21932_15_gram50_right := by decide +kernel

private def box21932_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram50_left.bind (run row21932Orientation.signs 20 0xa1878132827181328271813282718132827181328271437275327132803270328231732153213210))).map Grid.toRows)
private def box21932_15_gram51_run0 : Option (Grid 12) := box21932_15_gram51_run0Rows.map Grid.ofRows
private theorem box21932_15_gram51_run0_eq : (box21932_15_gram50_left.bind (run row21932Orientation.signs 20 0xa1878132827181328271813282718132827181328271437275327132803270328231732153213210)) = box21932_15_gram51_run0 := by decide +kernel

private theorem box21932_15_gram51_run : box21932_15_gram50_left.bind (run row21932Orientation.signs 20 0xa1878132827181328271813282718132827181328271437275327132803270328231732153213210) = box21932_15_gram51_run0 :=
  box21932_15_gram51_run0_eq

private def box21932_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram51_run0 0 0 2 4 (-96306991688262) false).map Grid.toRows)
private def box21932_15_gram51_left : Option (Grid 12) := box21932_15_gram51_leftRows.map Grid.ofRows
private theorem box21932_15_gram51_left_eq : splitChild? row21932Orientation.signs box21932_15_gram51_run0 0 0 2 4 (-96306991688262) false = box21932_15_gram51_left := by decide +kernel

private def box21932_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram51_run0 0 0 2 4 (-96306991688262) true).map Grid.toRows)
private def box21932_15_gram51_right : Option (Grid 12) := box21932_15_gram51_rightRows.map Grid.ofRows
private theorem box21932_15_gram51_right_eq : splitChild? row21932Orientation.signs box21932_15_gram51_run0 0 0 2 4 (-96306991688262) true = box21932_15_gram51_right := by decide +kernel

private def box21932_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram51_left.bind (run row21932Orientation.signs 32 0xa296a9b592b5b295b2a392a39573a253a532976195baa5b9b3a9a9b561a49573a342a532a1329761a960a086a674a27497649163a24343a286726372617260727642a3426142a0427042a241803140314321))).map Grid.toRows)
private def box21932_15_gram52_run0 : Option (Grid 12) := box21932_15_gram52_run0Rows.map Grid.ofRows
private theorem box21932_15_gram52_run0_eq : (box21932_15_gram51_left.bind (run row21932Orientation.signs 32 0xa296a9b592b5b295b2a392a39573a253a532976195baa5b9b3a9a9b561a49573a342a532a1329761a960a086a674a27497649163a24343a286726372617260727642a3426142a0427042a241803140314321)) = box21932_15_gram52_run0 := by decide +kernel

private def box21932_15_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram52_run0.bind (run row21932Orientation.signs 9 0xa296a9b592b5b295b2a392a39573a253a532))).map Grid.toRows)
private def box21932_15_gram52_run32 : Option (Grid 12) := box21932_15_gram52_run32Rows.map Grid.ofRows
private theorem box21932_15_gram52_run32_eq : (box21932_15_gram52_run0.bind (run row21932Orientation.signs 9 0xa296a9b592b5b295b2a392a39573a253a532)) = box21932_15_gram52_run32 := by decide +kernel

private theorem box21932_15_gram52_run : box21932_15_gram51_left.bind (run row21932Orientation.signs 41 0xa296a9b592b5b295b2a392a39573a253a532976195baa5b9b3a9a9b561a49573a342a532a1329761a960a086a674a27497649163a24343a286726372617260727642a3426142a0427042a241803140314321) = box21932_15_gram52_run32 :=
  run_from_eq row21932Orientation.signs 32 9 0xa296a9b592b5b295b2a392a39573a253a532976195baa5b9b3a9a9b561a49573a342a532a1329761a960a086a674a27497649163a24343a286726372617260727642a3426142a0427042a241803140314321 box21932_15_gram52_run0_eq (box21932_15_gram52_run32_eq)

def box21932_15_gram52 : Tree 12 := .close 41 0xa296a9b592b5b295b2a392a39573a253a532976195baa5b9b3a9a9b561a49573a342a532a1329761a960a086a674a27497649163a24343a286726372617260727642a3426142a0427042a241803140314321
private theorem box21932_15_gram52_checked : box21932_15_gram52.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram51_left = true :=
  Tree.checkToFrom_close_eq box21932_15_gram52_run (by decide +kernel)

private def box21932_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram51_right.bind (run row21932Orientation.signs 5 0xa042a674a27461727642))).map Grid.toRows)
private def box21932_15_gram53_run0 : Option (Grid 12) := box21932_15_gram53_run0Rows.map Grid.ofRows
private theorem box21932_15_gram53_run0_eq : (box21932_15_gram51_right.bind (run row21932Orientation.signs 5 0xa042a674a27461727642)) = box21932_15_gram53_run0 := by decide +kernel

private theorem box21932_15_gram53_run : box21932_15_gram51_right.bind (run row21932Orientation.signs 5 0xa042a674a27461727642) = box21932_15_gram53_run0 :=
  box21932_15_gram53_run0_eq

private def box21932_15_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram53_run0 0 0 1 2 (93464369077628) false).map Grid.toRows)
private def box21932_15_gram53_left : Option (Grid 12) := box21932_15_gram53_leftRows.map Grid.ofRows
private theorem box21932_15_gram53_left_eq : splitChild? row21932Orientation.signs box21932_15_gram53_run0 0 0 1 2 (93464369077628) false = box21932_15_gram53_left := by decide +kernel

private def box21932_15_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram53_run0 0 0 1 2 (93464369077628) true).map Grid.toRows)
private def box21932_15_gram53_right : Option (Grid 12) := box21932_15_gram53_rightRows.map Grid.ofRows
private theorem box21932_15_gram53_right_eq : splitChild? row21932Orientation.signs box21932_15_gram53_run0 0 0 1 2 (93464369077628) true = box21932_15_gram53_right := by decide +kernel

private def box21932_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram53_left.bind (run row21932Orientation.signs 32 0x63a9a9b595baa5b9a9b5a96095baa5b9a587a086a9b595738532827197618021a960a640a5b9a587a086a9b5738595739163867263728532753281327132827197618021a960a587a08673859163867263726072a3427142614270428532753281328032853182317321532140213210))).map Grid.toRows)
private def box21932_15_gram54_run0 : Option (Grid 12) := box21932_15_gram54_run0Rows.map Grid.ofRows
private theorem box21932_15_gram54_run0_eq : (box21932_15_gram53_left.bind (run row21932Orientation.signs 32 0x63a9a9b595baa5b9a9b5a96095baa5b9a587a086a9b595738532827197618021a960a640a5b9a587a086a9b5738595739163867263728532753281327132827197618021a960a587a08673859163867263726072a3427142614270428532753281328032853182317321532140213210)) = box21932_15_gram54_run0 := by decide +kernel

private def box21932_15_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram54_run0.bind (run row21932Orientation.signs 24 0x63a9a9b595baa5b9a9b5a96095baa5b9a587a086a9b595738532827197618021a960a640a5b9a587a086a9b573859573))).map Grid.toRows)
private def box21932_15_gram54_run32 : Option (Grid 12) := box21932_15_gram54_run32Rows.map Grid.ofRows
private theorem box21932_15_gram54_run32_eq : (box21932_15_gram54_run0.bind (run row21932Orientation.signs 24 0x63a9a9b595baa5b9a9b5a96095baa5b9a587a086a9b595738532827197618021a960a640a5b9a587a086a9b573859573)) = box21932_15_gram54_run32 := by decide +kernel

private theorem box21932_15_gram54_run : box21932_15_gram53_left.bind (run row21932Orientation.signs 56 0x63a9a9b595baa5b9a9b5a96095baa5b9a587a086a9b595738532827197618021a960a640a5b9a587a086a9b5738595739163867263728532753281327132827197618021a960a587a08673859163867263726072a3427142614270428532753281328032853182317321532140213210) = box21932_15_gram54_run32 :=
  run_from_eq row21932Orientation.signs 32 24 0x63a9a9b595baa5b9a9b5a96095baa5b9a587a086a9b595738532827197618021a960a640a5b9a587a086a9b5738595739163867263728532753281327132827197618021a960a587a08673859163867263726072a3427142614270428532753281328032853182317321532140213210 box21932_15_gram54_run0_eq (box21932_15_gram54_run32_eq)

def box21932_15_gram54 : Tree 12 := .close 56 0x63a9a9b595baa5b9a9b5a96095baa5b9a587a086a9b595738532827197618021a960a640a5b9a587a086a9b5738595739163867263728532753281327132827197618021a960a587a08673859163867263726072a3427142614270428532753281328032853182317321532140213210
private theorem box21932_15_gram54_checked : box21932_15_gram54.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram53_left = true :=
  Tree.checkToFrom_close_eq box21932_15_gram54_run (by decide +kernel)

private def box21932_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram53_right.bind (run row21932Orientation.signs 32 0x94534372946095baa5b9a587a9b59573a53285328271976140318521a960a0867385a2848273916386728472637243726072a3426142704275328432813271328032827185318231403154217321532143213210))).map Grid.toRows)
private def box21932_15_gram55_run0 : Option (Grid 12) := box21932_15_gram55_run0Rows.map Grid.ofRows
private theorem box21932_15_gram55_run0_eq : (box21932_15_gram53_right.bind (run row21932Orientation.signs 32 0x94534372946095baa5b9a587a9b59573a53285328271976140318521a960a0867385a2848273916386728472637243726072a3426142704275328432813271328032827185318231403154217321532143213210)) = box21932_15_gram55_run0 := by decide +kernel

private def box21932_15_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram55_run0.bind (run row21932Orientation.signs 10 0x94534372946095baa5b9a587a9b59573a5328532))).map Grid.toRows)
private def box21932_15_gram55_run32 : Option (Grid 12) := box21932_15_gram55_run32Rows.map Grid.ofRows
private theorem box21932_15_gram55_run32_eq : (box21932_15_gram55_run0.bind (run row21932Orientation.signs 10 0x94534372946095baa5b9a587a9b59573a5328532)) = box21932_15_gram55_run32 := by decide +kernel

private theorem box21932_15_gram55_run : box21932_15_gram53_right.bind (run row21932Orientation.signs 42 0x94534372946095baa5b9a587a9b59573a53285328271976140318521a960a0867385a2848273916386728472637243726072a3426142704275328432813271328032827185318231403154217321532143213210) = box21932_15_gram55_run32 :=
  run_from_eq row21932Orientation.signs 32 10 0x94534372946095baa5b9a587a9b59573a53285328271976140318521a960a0867385a2848273916386728472637243726072a3426142704275328432813271328032827185318231403154217321532143213210 box21932_15_gram55_run0_eq (box21932_15_gram55_run32_eq)

def box21932_15_gram55 : Tree 12 := .close 42 0x94534372946095baa5b9a587a9b59573a53285328271976140318521a960a0867385a2848273916386728472637243726072a3426142704275328432813271328032827185318231403154217321532143213210
private theorem box21932_15_gram55_checked : box21932_15_gram55.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram53_right = true :=
  Tree.checkToFrom_close_eq box21932_15_gram55_run (by decide +kernel)

def box21932_15_gram53 : Tree 12 := .split 5 0xa042a674a27461727642 1 2 (93464369077628) box21932_15_gram54 box21932_15_gram55
private theorem box21932_15_gram53_checked : box21932_15_gram53.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram51_right = true :=
  Tree.checkToFrom_split_eq box21932_15_gram53_run box21932_15_gram53_left_eq box21932_15_gram53_right_eq box21932_15_gram54_checked box21932_15_gram55_checked

def box21932_15_gram51 : Tree 12 := .split 20 0xa1878132827181328271813282718132827181328271437275327132803270328231732153213210 2 4 (-96306991688262) box21932_15_gram52 box21932_15_gram53
private theorem box21932_15_gram51_checked : box21932_15_gram51.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram50_left = true :=
  Tree.checkToFrom_split_eq box21932_15_gram51_run box21932_15_gram51_left_eq box21932_15_gram51_right_eq box21932_15_gram52_checked box21932_15_gram53_checked

private def box21932_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram50_right.bind (run row21932Orientation.signs 32 0x945343a25321432194602130321095baa5b9a587a387a287a9b57385a783a573957385738273a963a3826372607297627642a342a53275327032537197618231423170314031852154217321532143219260213092103210a387a2877385a67461749764a7838273916363724372617260727642a34261427532813271327032827185318231423173215321432121303210))).map Grid.toRows)
private def box21932_15_gram56_run0 : Option (Grid 12) := box21932_15_gram56_run0Rows.map Grid.ofRows
private theorem box21932_15_gram56_run0_eq : (box21932_15_gram50_right.bind (run row21932Orientation.signs 32 0x945343a25321432194602130321095baa5b9a587a387a287a9b57385a783a573957385738273a963a3826372607297627642a342a53275327032537197618231423170314031852154217321532143219260213092103210a387a2877385a67461749764a7838273916363724372617260727642a34261427532813271327032827185318231423173215321432121303210)) = box21932_15_gram56_run0 := by decide +kernel

private def box21932_15_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram56_run0.bind (run row21932Orientation.signs 32 0x945343a25321432194602130321095baa5b9a587a387a287a9b57385a783a573957385738273a963a3826372607297627642a342a53275327032537197618231423170314031852154217321532143219260))).map Grid.toRows)
private def box21932_15_gram56_run32 : Option (Grid 12) := box21932_15_gram56_run32Rows.map Grid.ofRows
private theorem box21932_15_gram56_run32_eq : (box21932_15_gram56_run0.bind (run row21932Orientation.signs 32 0x945343a25321432194602130321095baa5b9a587a387a287a9b57385a783a573957385738273a963a3826372607297627642a342a53275327032537197618231423170314031852154217321532143219260)) = box21932_15_gram56_run32 := by decide +kernel

private def box21932_15_gram56_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram56_run32.bind (run row21932Orientation.signs 9 0x945343a25321432194602130321095baa5b9))).map Grid.toRows)
private def box21932_15_gram56_run64 : Option (Grid 12) := box21932_15_gram56_run64Rows.map Grid.ofRows
private theorem box21932_15_gram56_run64_eq : (box21932_15_gram56_run32.bind (run row21932Orientation.signs 9 0x945343a25321432194602130321095baa5b9)) = box21932_15_gram56_run64 := by decide +kernel

private theorem box21932_15_gram56_run : box21932_15_gram50_right.bind (run row21932Orientation.signs 73 0x945343a25321432194602130321095baa5b9a587a387a287a9b57385a783a573957385738273a963a3826372607297627642a342a53275327032537197618231423170314031852154217321532143219260213092103210a387a2877385a67461749764a7838273916363724372617260727642a34261427532813271327032827185318231423173215321432121303210) = box21932_15_gram56_run64 :=
  run_from_eq row21932Orientation.signs 32 41 0x945343a25321432194602130321095baa5b9a587a387a287a9b57385a783a573957385738273a963a3826372607297627642a342a53275327032537197618231423170314031852154217321532143219260213092103210a387a2877385a67461749764a7838273916363724372617260727642a34261427532813271327032827185318231423173215321432121303210 box21932_15_gram56_run0_eq (run_from_eq row21932Orientation.signs 32 9 0x945343a25321432194602130321095baa5b9a587a387a287a9b57385a783a573957385738273a963a3826372607297627642a342a53275327032537197618231423170314031852154217321532143219260 box21932_15_gram56_run32_eq (box21932_15_gram56_run64_eq))

def box21932_15_gram56 : Tree 12 := .close 73 0x945343a25321432194602130321095baa5b9a587a387a287a9b57385a783a573957385738273a963a3826372607297627642a342a53275327032537197618231423170314031852154217321532143219260213092103210a387a2877385a67461749764a7838273916363724372617260727642a34261427532813271327032827185318231423173215321432121303210
private theorem box21932_15_gram56_checked : box21932_15_gram56.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram50_right = true :=
  Tree.checkToFrom_close_eq box21932_15_gram56_run (by decide +kernel)

def box21932_15_gram50 : Tree 12 := .split 5 0x9460a274a74343724321 1 2 (98301942399767) box21932_15_gram51 box21932_15_gram56
private theorem box21932_15_gram50_checked : box21932_15_gram50.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram49_left = true :=
  Tree.checkToFrom_split_eq box21932_15_gram50_run box21932_15_gram50_left_eq box21932_15_gram50_right_eq box21932_15_gram51_checked box21932_15_gram56_checked

private def box21932_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram49_right.bind (run row21932Orientation.signs 9 0x813282715432813282714372764281328271))).map Grid.toRows)
private def box21932_15_gram57_run0 : Option (Grid 12) := box21932_15_gram57_run0Rows.map Grid.ofRows
private theorem box21932_15_gram57_run0_eq : (box21932_15_gram49_right.bind (run row21932Orientation.signs 9 0x813282715432813282714372764281328271)) = box21932_15_gram57_run0 := by decide +kernel

private theorem box21932_15_gram57_run : box21932_15_gram49_right.bind (run row21932Orientation.signs 9 0x813282715432813282714372764281328271) = box21932_15_gram57_run0 :=
  box21932_15_gram57_run0_eq

private def box21932_15_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram57_run0 0 0 1 2 (98301942399767) false).map Grid.toRows)
private def box21932_15_gram57_left : Option (Grid 12) := box21932_15_gram57_leftRows.map Grid.ofRows
private theorem box21932_15_gram57_left_eq : splitChild? row21932Orientation.signs box21932_15_gram57_run0 0 0 1 2 (98301942399767) false = box21932_15_gram57_left := by decide +kernel

private def box21932_15_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram57_run0 0 0 1 2 (98301942399767) true).map Grid.toRows)
private def box21932_15_gram57_right : Option (Grid 12) := box21932_15_gram57_rightRows.map Grid.ofRows
private theorem box21932_15_gram57_right_eq : splitChild? row21932Orientation.signs box21932_15_gram57_run0 0 0 1 2 (98301942399767) true = box21932_15_gram57_right := by decide +kernel

private def box21932_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram57_left.bind (run row21932Orientation.signs 11 0x81328271946061728132713270328231502140213210))).map Grid.toRows)
private def box21932_15_gram58_run0 : Option (Grid 12) := box21932_15_gram58_run0Rows.map Grid.ofRows
private theorem box21932_15_gram58_run0_eq : (box21932_15_gram57_left.bind (run row21932Orientation.signs 11 0x81328271946061728132713270328231502140213210)) = box21932_15_gram58_run0 := by decide +kernel

private theorem box21932_15_gram58_run : box21932_15_gram57_left.bind (run row21932Orientation.signs 11 0x81328271946061728132713270328231502140213210) = box21932_15_gram58_run0 :=
  box21932_15_gram58_run0_eq

private def box21932_15_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram58_run0 0 0 2 4 (-77326814621216) false).map Grid.toRows)
private def box21932_15_gram58_left : Option (Grid 12) := box21932_15_gram58_leftRows.map Grid.ofRows
private theorem box21932_15_gram58_left_eq : splitChild? row21932Orientation.signs box21932_15_gram58_run0 0 0 2 4 (-77326814621216) false = box21932_15_gram58_left := by decide +kernel

private def box21932_15_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram58_run0 0 0 2 4 (-77326814621216) true).map Grid.toRows)
private def box21932_15_gram58_right : Option (Grid 12) := box21932_15_gram58_rightRows.map Grid.ofRows
private theorem box21932_15_gram58_right_eq : splitChild? row21932Orientation.signs box21932_15_gram58_run0 0 0 2 4 (-77326814621216) true = box21932_15_gram58_right := by decide +kernel

private def box21932_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram58_left.bind (run row21932Orientation.signs 15 0x81328271a042813282719460a274a7436072764270428132827140314321))).map Grid.toRows)
private def box21932_15_gram59_run0 : Option (Grid 12) := box21932_15_gram59_run0Rows.map Grid.ofRows
private theorem box21932_15_gram59_run0_eq : (box21932_15_gram58_left.bind (run row21932Orientation.signs 15 0x81328271a042813282719460a274a7436072764270428132827140314321)) = box21932_15_gram59_run0 := by decide +kernel

private theorem box21932_15_gram59_run : box21932_15_gram58_left.bind (run row21932Orientation.signs 15 0x81328271a042813282719460a274a7436072764270428132827140314321) = box21932_15_gram59_run0 :=
  box21932_15_gram59_run0_eq

private def box21932_15_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram59_run0 0 0 1 2 (93464369077628) false).map Grid.toRows)
private def box21932_15_gram59_left : Option (Grid 12) := box21932_15_gram59_leftRows.map Grid.ofRows
private theorem box21932_15_gram59_left_eq : splitChild? row21932Orientation.signs box21932_15_gram59_run0 0 0 1 2 (93464369077628) false = box21932_15_gram59_left := by decide +kernel

private def box21932_15_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram59_run0 0 0 1 2 (93464369077628) true).map Grid.toRows)
private def box21932_15_gram59_right : Option (Grid 12) := box21932_15_gram59_rightRows.map Grid.ofRows
private theorem box21932_15_gram59_right_eq : splitChild? row21932Orientation.signs box21932_15_gram59_run0 0 0 1 2 (93464369077628) true = box21932_15_gram59_right := by decide +kernel

private def box21932_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram59_left.bind (run row21932Orientation.signs 32 0xa096a9b595baa5b995b7a587a0b6b096b765b065b7a4a9b0b6a0b4a0b690b490a960a640a0b9b065b6a0b690a960a086b065a7849543867265728021b6909460b640b05460728532753284328132827197617021b4907385b0659163b0439043637265427142614275328132853182314031542173215321432150213210))).map Grid.toRows)
private def box21932_15_gram60_run0 : Option (Grid 12) := box21932_15_gram60_run0Rows.map Grid.ofRows
private theorem box21932_15_gram60_run0_eq : (box21932_15_gram59_left.bind (run row21932Orientation.signs 32 0xa096a9b595baa5b995b7a587a0b6b096b765b065b7a4a9b0b6a0b4a0b690b490a960a640a0b9b065b6a0b690a960a086b065a7849543867265728021b6909460b640b05460728532753284328132827197617021b4907385b0659163b0439043637265427142614275328132853182314031542173215321432150213210)) = box21932_15_gram60_run0 := by decide +kernel

private def box21932_15_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram60_run0.bind (run row21932Orientation.signs 31 0xa096a9b595baa5b995b7a587a0b6b096b765b065b7a4a9b0b6a0b4a0b690b490a960a640a0b9b065b6a0b690a960a086b065a7849543867265728021b690))).map Grid.toRows)
private def box21932_15_gram60_run32 : Option (Grid 12) := box21932_15_gram60_run32Rows.map Grid.ofRows
private theorem box21932_15_gram60_run32_eq : (box21932_15_gram60_run0.bind (run row21932Orientation.signs 31 0xa096a9b595baa5b995b7a587a0b6b096b765b065b7a4a9b0b6a0b4a0b690b490a960a640a0b9b065b6a0b690a960a086b065a7849543867265728021b690)) = box21932_15_gram60_run32 := by decide +kernel

private theorem box21932_15_gram60_run : box21932_15_gram59_left.bind (run row21932Orientation.signs 63 0xa096a9b595baa5b995b7a587a0b6b096b765b065b7a4a9b0b6a0b4a0b690b490a960a640a0b9b065b6a0b690a960a086b065a7849543867265728021b6909460b640b05460728532753284328132827197617021b4907385b0659163b0439043637265427142614275328132853182314031542173215321432150213210) = box21932_15_gram60_run32 :=
  run_from_eq row21932Orientation.signs 32 31 0xa096a9b595baa5b995b7a587a0b6b096b765b065b7a4a9b0b6a0b4a0b690b490a960a640a0b9b065b6a0b690a960a086b065a7849543867265728021b6909460b640b05460728532753284328132827197617021b4907385b0659163b0439043637265427142614275328132853182314031542173215321432150213210 box21932_15_gram60_run0_eq (box21932_15_gram60_run32_eq)

def box21932_15_gram60 : Tree 12 := .close 63 0xa096a9b595baa5b995b7a587a0b6b096b765b065b7a4a9b0b6a0b4a0b690b490a960a640a0b9b065b6a0b690a960a086b065a7849543867265728021b6909460b640b05460728532753284328132827197617021b4907385b0659163b0439043637265427142614275328132853182314031542173215321432150213210
private theorem box21932_15_gram60_checked : box21932_15_gram60.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram59_left = true :=
  Tree.checkToFrom_close_eq box21932_15_gram60_run (by decide +kernel)

private def box21932_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram59_right.bind (run row21932Orientation.signs 32 0x1032325153baa5b9b3a9a587a396a9b59573a38275328571537182719761a960a64095baa5b9a587a287a086a9b57385a284957391739163867263726072a34275328432813271328571537182719761803185217021a960a640a5b9a587a086a9b57385a6749573917391638672847263726072853275328132713282719761852180217021a960a640a587a0867385a7848573827380739163904386728472637261427042753284328132713282718531823140317321532143213210))).map Grid.toRows)
private def box21932_15_gram61_run0 : Option (Grid 12) := box21932_15_gram61_run0Rows.map Grid.ofRows
private theorem box21932_15_gram61_run0_eq : (box21932_15_gram59_right.bind (run row21932Orientation.signs 32 0x1032325153baa5b9b3a9a587a396a9b59573a38275328571537182719761a960a64095baa5b9a587a287a086a9b57385a284957391739163867263726072a34275328432813271328571537182719761803185217021a960a640a5b9a587a086a9b57385a6749573917391638672847263726072853275328132713282719761852180217021a960a640a587a0867385a7848573827380739163904386728472637261427042753284328132713282718531823140317321532143213210)) = box21932_15_gram61_run0 := by decide +kernel

private def box21932_15_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram61_run0.bind (run row21932Orientation.signs 32 0x1032325153baa5b9b3a9a587a396a9b59573a38275328571537182719761a960a64095baa5b9a587a287a086a9b57385a284957391739163867263726072a34275328432813271328571537182719761803185217021a960a640a5b9a587a086a9b57385a674957391739163867284726372607285327532813271328271))).map Grid.toRows)
private def box21932_15_gram61_run32 : Option (Grid 12) := box21932_15_gram61_run32Rows.map Grid.ofRows
private theorem box21932_15_gram61_run32_eq : (box21932_15_gram61_run0.bind (run row21932Orientation.signs 32 0x1032325153baa5b9b3a9a587a396a9b59573a38275328571537182719761a960a64095baa5b9a587a287a086a9b57385a284957391739163867263726072a34275328432813271328571537182719761803185217021a960a640a5b9a587a086a9b57385a674957391739163867284726372607285327532813271328271)) = box21932_15_gram61_run32 := by decide +kernel

private def box21932_15_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram61_run32.bind (run row21932Orientation.signs 31 0x1032325153baa5b9b3a9a587a396a9b59573a38275328571537182719761a960a64095baa5b9a587a287a086a9b57385a284957391739163867263726072))).map Grid.toRows)
private def box21932_15_gram61_run64 : Option (Grid 12) := box21932_15_gram61_run64Rows.map Grid.ofRows
private theorem box21932_15_gram61_run64_eq : (box21932_15_gram61_run32.bind (run row21932Orientation.signs 31 0x1032325153baa5b9b3a9a587a396a9b59573a38275328571537182719761a960a64095baa5b9a587a287a086a9b57385a284957391739163867263726072)) = box21932_15_gram61_run64 := by decide +kernel

private theorem box21932_15_gram61_run : box21932_15_gram59_right.bind (run row21932Orientation.signs 95 0x1032325153baa5b9b3a9a587a396a9b59573a38275328571537182719761a960a64095baa5b9a587a287a086a9b57385a284957391739163867263726072a34275328432813271328571537182719761803185217021a960a640a5b9a587a086a9b57385a6749573917391638672847263726072853275328132713282719761852180217021a960a640a587a0867385a7848573827380739163904386728472637261427042753284328132713282718531823140317321532143213210) = box21932_15_gram61_run64 :=
  run_from_eq row21932Orientation.signs 32 63 0x1032325153baa5b9b3a9a587a396a9b59573a38275328571537182719761a960a64095baa5b9a587a287a086a9b57385a284957391739163867263726072a34275328432813271328571537182719761803185217021a960a640a5b9a587a086a9b57385a6749573917391638672847263726072853275328132713282719761852180217021a960a640a587a0867385a7848573827380739163904386728472637261427042753284328132713282718531823140317321532143213210 box21932_15_gram61_run0_eq (run_from_eq row21932Orientation.signs 32 31 0x1032325153baa5b9b3a9a587a396a9b59573a38275328571537182719761a960a64095baa5b9a587a287a086a9b57385a284957391739163867263726072a34275328432813271328571537182719761803185217021a960a640a5b9a587a086a9b57385a674957391739163867284726372607285327532813271328271 box21932_15_gram61_run32_eq (box21932_15_gram61_run64_eq))

def box21932_15_gram61 : Tree 12 := .close 95 0x1032325153baa5b9b3a9a587a396a9b59573a38275328571537182719761a960a64095baa5b9a587a287a086a9b57385a284957391739163867263726072a34275328432813271328571537182719761803185217021a960a640a5b9a587a086a9b57385a6749573917391638672847263726072853275328132713282719761852180217021a960a640a587a0867385a7848573827380739163904386728472637261427042753284328132713282718531823140317321532143213210
private theorem box21932_15_gram61_checked : box21932_15_gram61.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram59_right = true :=
  Tree.checkToFrom_close_eq box21932_15_gram61_run (by decide +kernel)

def box21932_15_gram59 : Tree 12 := .split 15 0x81328271a042813282719460a274a7436072764270428132827140314321 1 2 (93464369077628) box21932_15_gram60 box21932_15_gram61
private theorem box21932_15_gram59_checked : box21932_15_gram59.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram58_left = true :=
  Tree.checkToFrom_split_eq box21932_15_gram59_run box21932_15_gram59_left_eq box21932_15_gram59_right_eq box21932_15_gram60_checked box21932_15_gram61_checked

private def box21932_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram58_right.bind (run row21932Orientation.signs 23 0x976281328271b4909460926092439043813282719460b065b0439043607276426542704281328271405154214321))).map Grid.toRows)
private def box21932_15_gram62_run0 : Option (Grid 12) := box21932_15_gram62_run0Rows.map Grid.ofRows
private theorem box21932_15_gram62_run0_eq : (box21932_15_gram58_right.bind (run row21932Orientation.signs 23 0x976281328271b4909460926092439043813282719460b065b0439043607276426542704281328271405154214321)) = box21932_15_gram62_run0 := by decide +kernel

private theorem box21932_15_gram62_run : box21932_15_gram58_right.bind (run row21932Orientation.signs 23 0x976281328271b4909460926092439043813282719460b065b0439043607276426542704281328271405154214321) = box21932_15_gram62_run0 :=
  box21932_15_gram62_run0_eq

private def box21932_15_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram62_run0 0 0 1 2 (93464369077628) false).map Grid.toRows)
private def box21932_15_gram62_left : Option (Grid 12) := box21932_15_gram62_leftRows.map Grid.ofRows
private theorem box21932_15_gram62_left_eq : splitChild? row21932Orientation.signs box21932_15_gram62_run0 0 0 1 2 (93464369077628) false = box21932_15_gram62_left := by decide +kernel

private def box21932_15_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram62_run0 0 0 1 2 (93464369077628) true).map Grid.toRows)
private def box21932_15_gram62_right : Option (Grid 12) := box21932_15_gram62_rightRows.map Grid.ofRows
private theorem box21932_15_gram62_right_eq : splitChild? row21932Orientation.signs box21932_15_gram62_run0 0 0 1 2 (93464369077628) true = box21932_15_gram62_right := by decide +kernel

private def box21932_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram62_left.bind (run row21932Orientation.signs 32 0x10b5b175b765b7a4b09490436572753294b0b4a0b690b4909460a08673858675b065a784853284328271b690b695b0549543b043904386726572607265427042753281328032405185318231542173215321432150213210))).map Grid.toRows)
private def box21932_15_gram63_run0 : Option (Grid 12) := box21932_15_gram63_run0Rows.map Grid.ofRows
private theorem box21932_15_gram63_run0_eq : (box21932_15_gram62_left.bind (run row21932Orientation.signs 32 0x10b5b175b765b7a4b09490436572753294b0b4a0b690b4909460a08673858675b065a784853284328271b690b695b0549543b043904386726572607265427042753281328032405185318231542173215321432150213210)) = box21932_15_gram63_run0 := by decide +kernel

private def box21932_15_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram63_run0.bind (run row21932Orientation.signs 12 0x10b5b175b765b7a4b09490436572753294b0b4a0b690b490))).map Grid.toRows)
private def box21932_15_gram63_run32 : Option (Grid 12) := box21932_15_gram63_run32Rows.map Grid.ofRows
private theorem box21932_15_gram63_run32_eq : (box21932_15_gram63_run0.bind (run row21932Orientation.signs 12 0x10b5b175b765b7a4b09490436572753294b0b4a0b690b490)) = box21932_15_gram63_run32 := by decide +kernel

private theorem box21932_15_gram63_run : box21932_15_gram62_left.bind (run row21932Orientation.signs 44 0x10b5b175b765b7a4b09490436572753294b0b4a0b690b4909460a08673858675b065a784853284328271b690b695b0549543b043904386726572607265427042753281328032405185318231542173215321432150213210) = box21932_15_gram63_run32 :=
  run_from_eq row21932Orientation.signs 32 12 0x10b5b175b765b7a4b09490436572753294b0b4a0b690b4909460a08673858675b065a784853284328271b690b695b0549543b043904386726572607265427042753281328032405185318231542173215321432150213210 box21932_15_gram63_run0_eq (box21932_15_gram63_run32_eq)

def box21932_15_gram63 : Tree 12 := .close 44 0x10b5b175b765b7a4b09490436572753294b0b4a0b690b4909460a08673858675b065a784853284328271b690b695b0549543b043904386726572607265427042753281328032405185318231542173215321432150213210
private theorem box21932_15_gram63_checked : box21932_15_gram63.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram62_left = true :=
  Tree.checkToFrom_close_eq box21932_15_gram63_run (by decide +kernel)

private def box21932_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram62_right.bind (run row21932Orientation.signs 32 0xb974b7649764b754975375325371954194b0b4a0b690b490946095baa5b9a587a086a9b5b7857385b865b06595739163904386726572637261728532753271328271976185218021b690a9609460a640a587a086b6957385a784b054957385738273917380739163b04390438672657284726372617260726542614270427532813271328271405185318231542173215321432150213210))).map Grid.toRows)
private def box21932_15_gram64_run0 : Option (Grid 12) := box21932_15_gram64_run0Rows.map Grid.ofRows
private theorem box21932_15_gram64_run0_eq : (box21932_15_gram62_right.bind (run row21932Orientation.signs 32 0xb974b7649764b754975375325371954194b0b4a0b690b490946095baa5b9a587a086a9b5b7857385b865b06595739163904386726572637261728532753271328271976185218021b690a9609460a640a587a086b6957385a784b054957385738273917380739163b04390438672657284726372617260726542614270427532813271328271405185318231542173215321432150213210)) = box21932_15_gram64_run0 := by decide +kernel

private def box21932_15_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram64_run0.bind (run row21932Orientation.signs 32 0xb974b7649764b754975375325371954194b0b4a0b690b490946095baa5b9a587a086a9b5b7857385b865b06595739163904386726572637261728532753271328271976185218021b690a9609460a640a587a086b6957385))).map Grid.toRows)
private def box21932_15_gram64_run32 : Option (Grid 12) := box21932_15_gram64_run32Rows.map Grid.ofRows
private theorem box21932_15_gram64_run32_eq : (box21932_15_gram64_run0.bind (run row21932Orientation.signs 32 0xb974b7649764b754975375325371954194b0b4a0b690b490946095baa5b9a587a086a9b5b7857385b865b06595739163904386726572637261728532753271328271976185218021b690a9609460a640a587a086b6957385)) = box21932_15_gram64_run32 := by decide +kernel

private def box21932_15_gram64_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram64_run32.bind (run row21932Orientation.signs 12 0xb974b7649764b754975375325371954194b0b4a0b690b490))).map Grid.toRows)
private def box21932_15_gram64_run64 : Option (Grid 12) := box21932_15_gram64_run64Rows.map Grid.ofRows
private theorem box21932_15_gram64_run64_eq : (box21932_15_gram64_run32.bind (run row21932Orientation.signs 12 0xb974b7649764b754975375325371954194b0b4a0b690b490)) = box21932_15_gram64_run64 := by decide +kernel

private theorem box21932_15_gram64_run : box21932_15_gram62_right.bind (run row21932Orientation.signs 76 0xb974b7649764b754975375325371954194b0b4a0b690b490946095baa5b9a587a086a9b5b7857385b865b06595739163904386726572637261728532753271328271976185218021b690a9609460a640a587a086b6957385a784b054957385738273917380739163b04390438672657284726372617260726542614270427532813271328271405185318231542173215321432150213210) = box21932_15_gram64_run64 :=
  run_from_eq row21932Orientation.signs 32 44 0xb974b7649764b754975375325371954194b0b4a0b690b490946095baa5b9a587a086a9b5b7857385b865b06595739163904386726572637261728532753271328271976185218021b690a9609460a640a587a086b6957385a784b054957385738273917380739163b04390438672657284726372617260726542614270427532813271328271405185318231542173215321432150213210 box21932_15_gram64_run0_eq (run_from_eq row21932Orientation.signs 32 12 0xb974b7649764b754975375325371954194b0b4a0b690b490946095baa5b9a587a086a9b5b7857385b865b06595739163904386726572637261728532753271328271976185218021b690a9609460a640a587a086b6957385 box21932_15_gram64_run32_eq (box21932_15_gram64_run64_eq))

def box21932_15_gram64 : Tree 12 := .close 76 0xb974b7649764b754975375325371954194b0b4a0b690b490946095baa5b9a587a086a9b5b7857385b865b06595739163904386726572637261728532753271328271976185218021b690a9609460a640a587a086b6957385a784b054957385738273917380739163b04390438672657284726372617260726542614270427532813271328271405185318231542173215321432150213210
private theorem box21932_15_gram64_checked : box21932_15_gram64.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram62_right = true :=
  Tree.checkToFrom_close_eq box21932_15_gram64_run (by decide +kernel)

def box21932_15_gram62 : Tree 12 := .split 23 0x976281328271b4909460926092439043813282719460b065b0439043607276426542704281328271405154214321 1 2 (93464369077628) box21932_15_gram63 box21932_15_gram64
private theorem box21932_15_gram62_checked : box21932_15_gram62.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram58_right = true :=
  Tree.checkToFrom_split_eq box21932_15_gram62_run box21932_15_gram62_left_eq box21932_15_gram62_right_eq box21932_15_gram63_checked box21932_15_gram64_checked

def box21932_15_gram58 : Tree 12 := .split 11 0x81328271946061728132713270328231502140213210 2 4 (-77326814621216) box21932_15_gram59 box21932_15_gram62
private theorem box21932_15_gram58_checked : box21932_15_gram58.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram57_left = true :=
  Tree.checkToFrom_split_eq box21932_15_gram58_run box21932_15_gram58_left_eq box21932_15_gram58_right_eq box21932_15_gram59_checked box21932_15_gram62_checked

private def box21932_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram57_right.bind (run row21932Orientation.signs 17 0x82318120321021838271321081328271823180212130321081328271823121303210))).map Grid.toRows)
private def box21932_15_gram65_run0 : Option (Grid 12) := box21932_15_gram65_run0Rows.map Grid.ofRows
private theorem box21932_15_gram65_run0_eq : (box21932_15_gram57_right.bind (run row21932Orientation.signs 17 0x82318120321021838271321081328271823180212130321081328271823121303210)) = box21932_15_gram65_run0 := by decide +kernel

private theorem box21932_15_gram65_run : box21932_15_gram57_right.bind (run row21932Orientation.signs 17 0x82318120321021838271321081328271823180212130321081328271823121303210) = box21932_15_gram65_run0 :=
  box21932_15_gram65_run0_eq

def box21932_15_gram65 : Tree 12 := .close 17 0x82318120321021838271321081328271823180212130321081328271823121303210
private theorem box21932_15_gram65_checked : box21932_15_gram65.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram57_right = true :=
  Tree.checkToFrom_close_eq box21932_15_gram65_run (by decide +kernel)

def box21932_15_gram57 : Tree 12 := .split 9 0x813282715432813282714372764281328271 1 2 (98301942399767) box21932_15_gram58 box21932_15_gram65
private theorem box21932_15_gram57_checked : box21932_15_gram57.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram49_right = true :=
  Tree.checkToFrom_split_eq box21932_15_gram57_run box21932_15_gram57_left_eq box21932_15_gram57_right_eq box21932_15_gram58_checked box21932_15_gram65_checked

def box21932_15_gram49 : Tree 12 := .split 9 0x823121303210213032102130321021303210 2 4 (-86816903154739) box21932_15_gram50 box21932_15_gram57
theorem box21932_15_gram49_checked : box21932_15_gram49.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram15_right = true :=
  Tree.checkToFrom_split_eq box21932_15_gram49_run box21932_15_gram49_left_eq box21932_15_gram49_right_eq box21932_15_gram50_checked box21932_15_gram57_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
