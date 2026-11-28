module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.Bounds

/-! # Gram checks for row 18909 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_13_gram240_run : box18909_13_gram192_right.bind (run row18909Orientation.signs 0 0x0) = box18909_13_gram192_right :=
  run_from_zero row18909Orientation.signs 0 box18909_13_gram192_right

private def box18909_13_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram192_right 0 0 5 9 (101132797984009) false).map Grid.toRows)
private def box18909_13_gram240_left : Option (Grid 12) := box18909_13_gram240_leftRows.map Grid.ofRows
private theorem box18909_13_gram240_left_eq : splitChild? row18909Orientation.signs box18909_13_gram192_right 0 0 5 9 (101132797984009) false = box18909_13_gram240_left := by decide +kernel

private def box18909_13_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram192_right 0 0 5 9 (101132797984009) true).map Grid.toRows)
private def box18909_13_gram240_right : Option (Grid 12) := box18909_13_gram240_rightRows.map Grid.ofRows
private theorem box18909_13_gram240_right_eq : splitChild? row18909Orientation.signs box18909_13_gram192_right 0 0 5 9 (101132797984009) true = box18909_13_gram240_right := by decide +kernel

private theorem box18909_13_gram241_run : box18909_13_gram240_left.bind (run row18909Orientation.signs 0 0x0) = box18909_13_gram240_left :=
  run_from_zero row18909Orientation.signs 0 box18909_13_gram240_left

private def box18909_13_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram240_left 0 0 1 9 (56644980149177) false).map Grid.toRows)
private def box18909_13_gram241_left : Option (Grid 12) := box18909_13_gram241_leftRows.map Grid.ofRows
private theorem box18909_13_gram241_left_eq : splitChild? row18909Orientation.signs box18909_13_gram240_left 0 0 1 9 (56644980149177) false = box18909_13_gram241_left := by decide +kernel

private def box18909_13_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram240_left 0 0 1 9 (56644980149177) true).map Grid.toRows)
private def box18909_13_gram241_right : Option (Grid 12) := box18909_13_gram241_rightRows.map Grid.ofRows
private theorem box18909_13_gram241_right_eq : splitChild? row18909Orientation.signs box18909_13_gram240_left 0 0 1 9 (56644980149177) true = box18909_13_gram241_right := by decide +kernel

private def box18909_13_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram241_left.bind (run row18909Orientation.signs 11 0x91529251923121303210219592312130321021939251))).map Grid.toRows)
private def box18909_13_gram242_run0 : Option (Grid 12) := box18909_13_gram242_run0Rows.map Grid.ofRows
private theorem box18909_13_gram242_run0_eq : (box18909_13_gram241_left.bind (run row18909Orientation.signs 11 0x91529251923121303210219592312130321021939251)) = box18909_13_gram242_run0 := by decide +kernel

private theorem box18909_13_gram242_run : box18909_13_gram241_left.bind (run row18909Orientation.signs 11 0x91529251923121303210219592312130321021939251) = box18909_13_gram242_run0 :=
  box18909_13_gram242_run0_eq

def box18909_13_gram242 : Tree 12 := .close 11 0x91529251923121303210219592312130321021939251
private theorem box18909_13_gram242_checked : box18909_13_gram242.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram241_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram242_run (by decide +kernel)

private def box18909_13_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram241_right.bind (run row18909Orientation.signs 2 0x54919051))).map Grid.toRows)
private def box18909_13_gram243_run0 : Option (Grid 12) := box18909_13_gram243_run0Rows.map Grid.ofRows
private theorem box18909_13_gram243_run0_eq : (box18909_13_gram241_right.bind (run row18909Orientation.signs 2 0x54919051)) = box18909_13_gram243_run0 := by decide +kernel

private theorem box18909_13_gram243_run : box18909_13_gram241_right.bind (run row18909Orientation.signs 2 0x54919051) = box18909_13_gram243_run0 :=
  box18909_13_gram243_run0_eq

private def box18909_13_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram243_run0 0 0 3 9 (-50342003818984) false).map Grid.toRows)
private def box18909_13_gram243_left : Option (Grid 12) := box18909_13_gram243_leftRows.map Grid.ofRows
private theorem box18909_13_gram243_left_eq : splitChild? row18909Orientation.signs box18909_13_gram243_run0 0 0 3 9 (-50342003818984) false = box18909_13_gram243_left := by decide +kernel

private def box18909_13_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram243_run0 0 0 3 9 (-50342003818984) true).map Grid.toRows)
private def box18909_13_gram243_right : Option (Grid 12) := box18909_13_gram243_rightRows.map Grid.ofRows
private theorem box18909_13_gram243_right_eq : splitChild? row18909Orientation.signs box18909_13_gram243_run0 0 0 3 9 (-50342003818984) true = box18909_13_gram243_right := by decide +kernel

private def box18909_13_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram243_left.bind (run row18909Orientation.signs 1 0x6390))).map Grid.toRows)
private def box18909_13_gram244_run0 : Option (Grid 12) := box18909_13_gram244_run0Rows.map Grid.ofRows
private theorem box18909_13_gram244_run0_eq : (box18909_13_gram243_left.bind (run row18909Orientation.signs 1 0x6390)) = box18909_13_gram244_run0 := by decide +kernel

private theorem box18909_13_gram244_run : box18909_13_gram243_left.bind (run row18909Orientation.signs 1 0x6390) = box18909_13_gram244_run0 :=
  box18909_13_gram244_run0_eq

private def box18909_13_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram244_run0 0 0 5 9 (85414504669205) false).map Grid.toRows)
private def box18909_13_gram244_left : Option (Grid 12) := box18909_13_gram244_leftRows.map Grid.ofRows
private theorem box18909_13_gram244_left_eq : splitChild? row18909Orientation.signs box18909_13_gram244_run0 0 0 5 9 (85414504669205) false = box18909_13_gram244_left := by decide +kernel

private def box18909_13_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram244_run0 0 0 5 9 (85414504669205) true).map Grid.toRows)
private def box18909_13_gram244_right : Option (Grid 12) := box18909_13_gram244_rightRows.map Grid.ofRows
private theorem box18909_13_gram244_right_eq : splitChild? row18909Orientation.signs box18909_13_gram244_run0 0 0 5 9 (85414504669205) true = box18909_13_gram244_right := by decide +kernel

private def box18909_13_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram244_left.bind (run row18909Orientation.signs 1 0x4395))).map Grid.toRows)
private def box18909_13_gram245_run0 : Option (Grid 12) := box18909_13_gram245_run0Rows.map Grid.ofRows
private theorem box18909_13_gram245_run0_eq : (box18909_13_gram244_left.bind (run row18909Orientation.signs 1 0x4395)) = box18909_13_gram245_run0 := by decide +kernel

private theorem box18909_13_gram245_run : box18909_13_gram244_left.bind (run row18909Orientation.signs 1 0x4395) = box18909_13_gram245_run0 :=
  box18909_13_gram245_run0_eq

private def box18909_13_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram245_run0 0 0 1 9 (71126324172602) false).map Grid.toRows)
private def box18909_13_gram245_left : Option (Grid 12) := box18909_13_gram245_leftRows.map Grid.ofRows
private theorem box18909_13_gram245_left_eq : splitChild? row18909Orientation.signs box18909_13_gram245_run0 0 0 1 9 (71126324172602) false = box18909_13_gram245_left := by decide +kernel

private def box18909_13_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram245_run0 0 0 1 9 (71126324172602) true).map Grid.toRows)
private def box18909_13_gram245_right : Option (Grid 12) := box18909_13_gram245_rightRows.map Grid.ofRows
private theorem box18909_13_gram245_right_eq : splitChild? row18909Orientation.signs box18909_13_gram245_run0 0 0 1 9 (71126324172602) true = box18909_13_gram245_right := by decide +kernel

private def box18909_13_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram245_left.bind (run row18909Orientation.signs 23 0x91626152653263919241423121303210429661946493925321536392925163902130321092532153539143919031))).map Grid.toRows)
private def box18909_13_gram246_run0 : Option (Grid 12) := box18909_13_gram246_run0Rows.map Grid.ofRows
private theorem box18909_13_gram246_run0_eq : (box18909_13_gram245_left.bind (run row18909Orientation.signs 23 0x91626152653263919241423121303210429661946493925321536392925163902130321092532153539143919031)) = box18909_13_gram246_run0 := by decide +kernel

private theorem box18909_13_gram246_run : box18909_13_gram245_left.bind (run row18909Orientation.signs 23 0x91626152653263919241423121303210429661946493925321536392925163902130321092532153539143919031) = box18909_13_gram246_run0 :=
  box18909_13_gram246_run0_eq

def box18909_13_gram246 : Tree 12 := .close 23 0x91626152653263919241423121303210429661946493925321536392925163902130321092532153539143919031
private theorem box18909_13_gram246_checked : box18909_13_gram246.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram245_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram246_run (by decide +kernel)

private def box18909_13_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram245_right.bind (run row18909Orientation.signs 9 0x619464939253639065935491439190519031))).map Grid.toRows)
private def box18909_13_gram247_run0 : Option (Grid 12) := box18909_13_gram247_run0Rows.map Grid.ofRows
private theorem box18909_13_gram247_run0_eq : (box18909_13_gram245_right.bind (run row18909Orientation.signs 9 0x619464939253639065935491439190519031)) = box18909_13_gram247_run0 := by decide +kernel

private theorem box18909_13_gram247_run : box18909_13_gram245_right.bind (run row18909Orientation.signs 9 0x619464939253639065935491439190519031) = box18909_13_gram247_run0 :=
  box18909_13_gram247_run0_eq

private def box18909_13_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram247_run0 0 0 3 9 (-61671859677312) false).map Grid.toRows)
private def box18909_13_gram247_left : Option (Grid 12) := box18909_13_gram247_leftRows.map Grid.ofRows
private theorem box18909_13_gram247_left_eq : splitChild? row18909Orientation.signs box18909_13_gram247_run0 0 0 3 9 (-61671859677312) false = box18909_13_gram247_left := by decide +kernel

private def box18909_13_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram247_run0 0 0 3 9 (-61671859677312) true).map Grid.toRows)
private def box18909_13_gram247_right : Option (Grid 12) := box18909_13_gram247_rightRows.map Grid.ofRows
private theorem box18909_13_gram247_right_eq : splitChild? row18909Orientation.signs box18909_13_gram247_run0 0 0 3 9 (-61671859677312) true = box18909_13_gram247_right := by decide +kernel

private def box18909_13_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram247_left.bind (run row18909Orientation.signs 18 0x916561946453653263913210219663956194645392536152653263915391439163903290))).map Grid.toRows)
private def box18909_13_gram248_run0 : Option (Grid 12) := box18909_13_gram248_run0Rows.map Grid.ofRows
private theorem box18909_13_gram248_run0_eq : (box18909_13_gram247_left.bind (run row18909Orientation.signs 18 0x916561946453653263913210219663956194645392536152653263915391439163903290)) = box18909_13_gram248_run0 := by decide +kernel

private theorem box18909_13_gram248_run : box18909_13_gram247_left.bind (run row18909Orientation.signs 18 0x916561946453653263913210219663956194645392536152653263915391439163903290) = box18909_13_gram248_run0 :=
  box18909_13_gram248_run0_eq

def box18909_13_gram248 : Tree 12 := .close 18 0x916561946453653263913210219663956194645392536152653263915391439163903290
private theorem box18909_13_gram248_checked : box18909_13_gram248.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram247_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram248_run (by decide +kernel)

private def box18909_13_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram247_right.bind (run row18909Orientation.signs 18 0x219661956194645392536392615265326391213032106194649392532153539143916390))).map Grid.toRows)
private def box18909_13_gram249_run0 : Option (Grid 12) := box18909_13_gram249_run0Rows.map Grid.ofRows
private theorem box18909_13_gram249_run0_eq : (box18909_13_gram247_right.bind (run row18909Orientation.signs 18 0x219661956194645392536392615265326391213032106194649392532153539143916390)) = box18909_13_gram249_run0 := by decide +kernel

private theorem box18909_13_gram249_run : box18909_13_gram247_right.bind (run row18909Orientation.signs 18 0x219661956194645392536392615265326391213032106194649392532153539143916390) = box18909_13_gram249_run0 :=
  box18909_13_gram249_run0_eq

def box18909_13_gram249 : Tree 12 := .close 18 0x219661956194645392536392615265326391213032106194649392532153539143916390
private theorem box18909_13_gram249_checked : box18909_13_gram249.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram247_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram249_run (by decide +kernel)

def box18909_13_gram247 : Tree 12 := .split 9 0x619464939253639065935491439190519031 3 9 (-61671859677312) box18909_13_gram248 box18909_13_gram249
private theorem box18909_13_gram247_checked : box18909_13_gram247.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram245_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram247_run box18909_13_gram247_left_eq box18909_13_gram247_right_eq box18909_13_gram248_checked box18909_13_gram249_checked

def box18909_13_gram245 : Tree 12 := .split 1 0x4395 1 9 (71126324172602) box18909_13_gram246 box18909_13_gram247
private theorem box18909_13_gram245_checked : box18909_13_gram245.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram244_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram245_run box18909_13_gram245_left_eq box18909_13_gram245_right_eq box18909_13_gram246_checked box18909_13_gram247_checked

private def box18909_13_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram244_right.bind (run row18909Orientation.signs 4 0x6395439565932153))).map Grid.toRows)
private def box18909_13_gram250_run0 : Option (Grid 12) := box18909_13_gram250_run0Rows.map Grid.ofRows
private theorem box18909_13_gram250_run0_eq : (box18909_13_gram244_right.bind (run row18909Orientation.signs 4 0x6395439565932153)) = box18909_13_gram250_run0 := by decide +kernel

private theorem box18909_13_gram250_run : box18909_13_gram244_right.bind (run row18909Orientation.signs 4 0x6395439565932153) = box18909_13_gram250_run0 :=
  box18909_13_gram250_run0_eq

private def box18909_13_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram250_run0 0 0 1 9 (71126324172602) false).map Grid.toRows)
private def box18909_13_gram250_left : Option (Grid 12) := box18909_13_gram250_leftRows.map Grid.ofRows
private theorem box18909_13_gram250_left_eq : splitChild? row18909Orientation.signs box18909_13_gram250_run0 0 0 1 9 (71126324172602) false = box18909_13_gram250_left := by decide +kernel

private def box18909_13_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram250_run0 0 0 1 9 (71126324172602) true).map Grid.toRows)
private def box18909_13_gram250_right : Option (Grid 12) := box18909_13_gram250_rightRows.map Grid.ofRows
private theorem box18909_13_gram250_right_eq : splitChild? row18909Orientation.signs box18909_13_gram250_run0 0 0 1 9 (71126324172602) true = box18909_13_gram250_right := by decide +kernel

private def box18909_13_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram250_left.bind (run row18909Orientation.signs 16 0x2196619464936392619261526532925192316390213032102193439192519051))).map Grid.toRows)
private def box18909_13_gram251_run0 : Option (Grid 12) := box18909_13_gram251_run0Rows.map Grid.ofRows
private theorem box18909_13_gram251_run0_eq : (box18909_13_gram250_left.bind (run row18909Orientation.signs 16 0x2196619464936392619261526532925192316390213032102193439192519051)) = box18909_13_gram251_run0 := by decide +kernel

private theorem box18909_13_gram251_run : box18909_13_gram250_left.bind (run row18909Orientation.signs 16 0x2196619464936392619261526532925192316390213032102193439192519051) = box18909_13_gram251_run0 :=
  box18909_13_gram251_run0_eq

def box18909_13_gram251 : Tree 12 := .close 16 0x2196619464936392619261526532925192316390213032102193439192519051
private theorem box18909_13_gram251_checked : box18909_13_gram251.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram250_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram251_run (by decide +kernel)

private def box18909_13_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram250_right.bind (run row18909Orientation.signs 32 0x432121303210429621966195619464539253639265326391926163902130321021966194645392536152605265326391502163902130321061946453215360526532905150216390213032102153605290515021213032102153549153914391903121303210))).map Grid.toRows)
private def box18909_13_gram252_run0 : Option (Grid 12) := box18909_13_gram252_run0Rows.map Grid.ofRows
private theorem box18909_13_gram252_run0_eq : (box18909_13_gram250_right.bind (run row18909Orientation.signs 32 0x432121303210429621966195619464539253639265326391926163902130321021966194645392536152605265326391502163902130321061946453215360526532905150216390213032102153605290515021213032102153549153914391903121303210)) = box18909_13_gram252_run0 := by decide +kernel

private def box18909_13_gram252_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram252_run0.bind (run row18909Orientation.signs 19 0x4321213032104296219661956194645392536392653263919261639021303210219661946453))).map Grid.toRows)
private def box18909_13_gram252_run32 : Option (Grid 12) := box18909_13_gram252_run32Rows.map Grid.ofRows
private theorem box18909_13_gram252_run32_eq : (box18909_13_gram252_run0.bind (run row18909Orientation.signs 19 0x4321213032104296219661956194645392536392653263919261639021303210219661946453)) = box18909_13_gram252_run32 := by decide +kernel

private theorem box18909_13_gram252_run : box18909_13_gram250_right.bind (run row18909Orientation.signs 51 0x432121303210429621966195619464539253639265326391926163902130321021966194645392536152605265326391502163902130321061946453215360526532905150216390213032102153605290515021213032102153549153914391903121303210) = box18909_13_gram252_run32 :=
  run_from_eq row18909Orientation.signs 32 19 0x432121303210429621966195619464539253639265326391926163902130321021966194645392536152605265326391502163902130321061946453215360526532905150216390213032102153605290515021213032102153549153914391903121303210 box18909_13_gram252_run0_eq (box18909_13_gram252_run32_eq)

def box18909_13_gram252 : Tree 12 := .close 51 0x432121303210429621966195619464539253639265326391926163902130321021966194645392536152605265326391502163902130321061946453215360526532905150216390213032102153605290515021213032102153549153914391903121303210
private theorem box18909_13_gram252_checked : box18909_13_gram252.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram250_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram252_run (by decide +kernel)

def box18909_13_gram250 : Tree 12 := .split 4 0x6395439565932153 1 9 (71126324172602) box18909_13_gram251 box18909_13_gram252
private theorem box18909_13_gram250_checked : box18909_13_gram250.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram244_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram250_run box18909_13_gram250_left_eq box18909_13_gram250_right_eq box18909_13_gram251_checked box18909_13_gram252_checked

def box18909_13_gram244 : Tree 12 := .split 1 0x6390 5 9 (85414504669205) box18909_13_gram245 box18909_13_gram250
private theorem box18909_13_gram244_checked : box18909_13_gram244.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram243_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram244_run box18909_13_gram244_left_eq box18909_13_gram244_right_eq box18909_13_gram245_checked box18909_13_gram250_checked

private def box18909_13_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram243_right.bind (run row18909Orientation.signs 28 0x9432924132414231432121303210429621966194649361936392923163902130321021939253609243919231213032104395219392535391))).map Grid.toRows)
private def box18909_13_gram253_run0 : Option (Grid 12) := box18909_13_gram253_run0Rows.map Grid.ofRows
private theorem box18909_13_gram253_run0_eq : (box18909_13_gram243_right.bind (run row18909Orientation.signs 28 0x9432924132414231432121303210429621966194649361936392923163902130321021939253609243919231213032104395219392535391)) = box18909_13_gram253_run0 := by decide +kernel

private theorem box18909_13_gram253_run : box18909_13_gram243_right.bind (run row18909Orientation.signs 28 0x9432924132414231432121303210429621966194649361936392923163902130321021939253609243919231213032104395219392535391) = box18909_13_gram253_run0 :=
  box18909_13_gram253_run0_eq

def box18909_13_gram253 : Tree 12 := .close 28 0x9432924132414231432121303210429621966194649361936392923163902130321021939253609243919231213032104395219392535391
private theorem box18909_13_gram253_checked : box18909_13_gram253.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram243_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram253_run (by decide +kernel)

def box18909_13_gram243 : Tree 12 := .split 2 0x54919051 3 9 (-50342003818984) box18909_13_gram244 box18909_13_gram253
private theorem box18909_13_gram243_checked : box18909_13_gram243.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram241_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram243_run box18909_13_gram243_left_eq box18909_13_gram243_right_eq box18909_13_gram244_checked box18909_13_gram253_checked

def box18909_13_gram241 : Tree 12 := .split 0 0x0 1 9 (56644980149177) box18909_13_gram242 box18909_13_gram243
private theorem box18909_13_gram241_checked : box18909_13_gram241.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram240_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram241_run box18909_13_gram241_left_eq box18909_13_gram241_right_eq box18909_13_gram242_checked box18909_13_gram243_checked

private theorem box18909_13_gram254_run : box18909_13_gram240_right.bind (run row18909Orientation.signs 0 0x0) = box18909_13_gram240_right :=
  run_from_zero row18909Orientation.signs 0 box18909_13_gram240_right

private def box18909_13_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram240_right 0 0 1 9 (56644980149177) false).map Grid.toRows)
private def box18909_13_gram254_left : Option (Grid 12) := box18909_13_gram254_leftRows.map Grid.ofRows
private theorem box18909_13_gram254_left_eq : splitChild? row18909Orientation.signs box18909_13_gram240_right 0 0 1 9 (56644980149177) false = box18909_13_gram254_left := by decide +kernel

private def box18909_13_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram240_right 0 0 1 9 (56644980149177) true).map Grid.toRows)
private def box18909_13_gram254_right : Option (Grid 12) := box18909_13_gram254_rightRows.map Grid.ofRows
private theorem box18909_13_gram254_right_eq : splitChild? row18909Orientation.signs box18909_13_gram240_right 0 0 1 9 (56644980149177) true = box18909_13_gram254_right := by decide +kernel

private def box18909_13_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram254_left.bind (run row18909Orientation.signs 3 0x915292519231))).map Grid.toRows)
private def box18909_13_gram255_run0 : Option (Grid 12) := box18909_13_gram255_run0Rows.map Grid.ofRows
private theorem box18909_13_gram255_run0_eq : (box18909_13_gram254_left.bind (run row18909Orientation.signs 3 0x915292519231)) = box18909_13_gram255_run0 := by decide +kernel

private theorem box18909_13_gram255_run : box18909_13_gram254_left.bind (run row18909Orientation.signs 3 0x915292519231) = box18909_13_gram255_run0 :=
  box18909_13_gram255_run0_eq

def box18909_13_gram255 : Tree 12 := .close 3 0x915292519231
private theorem box18909_13_gram255_checked : box18909_13_gram255.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram254_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram255_run (by decide +kernel)

private def box18909_13_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram254_right.bind (run row18909Orientation.signs 3 0x219392519051))).map Grid.toRows)
private def box18909_13_gram256_run0 : Option (Grid 12) := box18909_13_gram256_run0Rows.map Grid.ofRows
private theorem box18909_13_gram256_run0_eq : (box18909_13_gram254_right.bind (run row18909Orientation.signs 3 0x219392519051)) = box18909_13_gram256_run0 := by decide +kernel

private theorem box18909_13_gram256_run : box18909_13_gram254_right.bind (run row18909Orientation.signs 3 0x219392519051) = box18909_13_gram256_run0 :=
  box18909_13_gram256_run0_eq

private def box18909_13_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram256_run0 0 0 3 9 (-50342003818984) false).map Grid.toRows)
private def box18909_13_gram256_left : Option (Grid 12) := box18909_13_gram256_leftRows.map Grid.ofRows
private theorem box18909_13_gram256_left_eq : splitChild? row18909Orientation.signs box18909_13_gram256_run0 0 0 3 9 (-50342003818984) false = box18909_13_gram256_left := by decide +kernel

private def box18909_13_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram256_run0 0 0 3 9 (-50342003818984) true).map Grid.toRows)
private def box18909_13_gram256_right : Option (Grid 12) := box18909_13_gram256_rightRows.map Grid.ofRows
private theorem box18909_13_gram256_right_eq : splitChild? row18909Orientation.signs box18909_13_gram256_run0 0 0 3 9 (-50342003818984) true = box18909_13_gram256_right := by decide +kernel

private def box18909_13_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram256_left.bind (run row18909Orientation.signs 32 0x21939251905192312130321021936052925121303210219392519231502121303210219392519231213032102193925121303210219392519231903121303210))).map Grid.toRows)
private def box18909_13_gram257_run0 : Option (Grid 12) := box18909_13_gram257_run0Rows.map Grid.ofRows
private theorem box18909_13_gram257_run0_eq : (box18909_13_gram256_left.bind (run row18909Orientation.signs 32 0x21939251905192312130321021936052925121303210219392519231502121303210219392519231213032102193925121303210219392519231903121303210)) = box18909_13_gram257_run0 := by decide +kernel

private theorem box18909_13_gram257_run : box18909_13_gram256_left.bind (run row18909Orientation.signs 32 0x21939251905192312130321021936052925121303210219392519231502121303210219392519231213032102193925121303210219392519231903121303210) = box18909_13_gram257_run0 :=
  box18909_13_gram257_run0_eq

private def box18909_13_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram257_run0 0 0 5 9 (116851091298813) false).map Grid.toRows)
private def box18909_13_gram257_left : Option (Grid 12) := box18909_13_gram257_leftRows.map Grid.ofRows
private theorem box18909_13_gram257_left_eq : splitChild? row18909Orientation.signs box18909_13_gram257_run0 0 0 5 9 (116851091298813) false = box18909_13_gram257_left := by decide +kernel

private def box18909_13_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram257_run0 0 0 5 9 (116851091298813) true).map Grid.toRows)
private def box18909_13_gram257_right : Option (Grid 12) := box18909_13_gram257_rightRows.map Grid.ofRows
private theorem box18909_13_gram257_right_eq : splitChild? row18909Orientation.signs box18909_13_gram257_run0 0 0 5 9 (116851091298813) true = box18909_13_gram257_right := by decide +kernel

private def box18909_13_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram257_left.bind (run row18909Orientation.signs 8 0x63903210639543952193549121303210))).map Grid.toRows)
private def box18909_13_gram258_run0 : Option (Grid 12) := box18909_13_gram258_run0Rows.map Grid.ofRows
private theorem box18909_13_gram258_run0_eq : (box18909_13_gram257_left.bind (run row18909Orientation.signs 8 0x63903210639543952193549121303210)) = box18909_13_gram258_run0 := by decide +kernel

private theorem box18909_13_gram258_run : box18909_13_gram257_left.bind (run row18909Orientation.signs 8 0x63903210639543952193549121303210) = box18909_13_gram258_run0 :=
  box18909_13_gram258_run0_eq

private def box18909_13_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram258_run0 0 0 1 9 (71126324172602) false).map Grid.toRows)
private def box18909_13_gram258_left : Option (Grid 12) := box18909_13_gram258_leftRows.map Grid.ofRows
private theorem box18909_13_gram258_left_eq : splitChild? row18909Orientation.signs box18909_13_gram258_run0 0 0 1 9 (71126324172602) false = box18909_13_gram258_left := by decide +kernel

private def box18909_13_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram258_run0 0 0 1 9 (71126324172602) true).map Grid.toRows)
private def box18909_13_gram258_right : Option (Grid 12) := box18909_13_gram258_rightRows.map Grid.ofRows
private theorem box18909_13_gram258_right_eq : splitChild? row18909Orientation.signs box18909_13_gram258_run0 0 0 1 9 (71126324172602) true = box18909_13_gram258_right := by decide +kernel

private def box18909_13_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram258_left.bind (run row18909Orientation.signs 10 0x2196619464936392619261526532539143919231))).map Grid.toRows)
private def box18909_13_gram259_run0 : Option (Grid 12) := box18909_13_gram259_run0Rows.map Grid.ofRows
private theorem box18909_13_gram259_run0_eq : (box18909_13_gram258_left.bind (run row18909Orientation.signs 10 0x2196619464936392619261526532539143919231)) = box18909_13_gram259_run0 := by decide +kernel

private theorem box18909_13_gram259_run : box18909_13_gram258_left.bind (run row18909Orientation.signs 10 0x2196619464936392619261526532539143919231) = box18909_13_gram259_run0 :=
  box18909_13_gram259_run0_eq

def box18909_13_gram259 : Tree 12 := .close 10 0x2196619464936392619261526532539143919231
private theorem box18909_13_gram259_checked : box18909_13_gram259.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram258_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram259_run (by decide +kernel)

private def box18909_13_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram258_right.bind (run row18909Orientation.signs 28 0x9632639132919261923163212130321021966194615265326432639192314231321042966194219364536152653254915391439142919251))).map Grid.toRows)
private def box18909_13_gram260_run0 : Option (Grid 12) := box18909_13_gram260_run0Rows.map Grid.ofRows
private theorem box18909_13_gram260_run0_eq : (box18909_13_gram258_right.bind (run row18909Orientation.signs 28 0x9632639132919261923163212130321021966194615265326432639192314231321042966194219364536152653254915391439142919251)) = box18909_13_gram260_run0 := by decide +kernel

private theorem box18909_13_gram260_run : box18909_13_gram258_right.bind (run row18909Orientation.signs 28 0x9632639132919261923163212130321021966194615265326432639192314231321042966194219364536152653254915391439142919251) = box18909_13_gram260_run0 :=
  box18909_13_gram260_run0_eq

def box18909_13_gram260 : Tree 12 := .close 28 0x9632639132919261923163212130321021966194615265326432639192314231321042966194219364536152653254915391439142919251
private theorem box18909_13_gram260_checked : box18909_13_gram260.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram258_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram260_run (by decide +kernel)

def box18909_13_gram258 : Tree 12 := .split 8 0x63903210639543952193549121303210 1 9 (71126324172602) box18909_13_gram259 box18909_13_gram260
private theorem box18909_13_gram258_checked : box18909_13_gram258.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram257_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram258_run box18909_13_gram258_left_eq box18909_13_gram258_right_eq box18909_13_gram259_checked box18909_13_gram260_checked

private def box18909_13_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram257_right.bind (run row18909Orientation.signs 32 0x3264429392636492639243929362429192516431923163214321213032104296219561946453639243926152653291324291925142519231213032106395219363925491539192519231639021303210))).map Grid.toRows)
private def box18909_13_gram261_run0 : Option (Grid 12) := box18909_13_gram261_run0Rows.map Grid.ofRows
private theorem box18909_13_gram261_run0_eq : (box18909_13_gram257_right.bind (run row18909Orientation.signs 32 0x3264429392636492639243929362429192516431923163214321213032104296219561946453639243926152653291324291925142519231213032106395219363925491539192519231639021303210)) = box18909_13_gram261_run0 := by decide +kernel

private def box18909_13_gram261_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram261_run0.bind (run row18909Orientation.signs 8 0x32644293926364926392439293624291))).map Grid.toRows)
private def box18909_13_gram261_run32 : Option (Grid 12) := box18909_13_gram261_run32Rows.map Grid.ofRows
private theorem box18909_13_gram261_run32_eq : (box18909_13_gram261_run0.bind (run row18909Orientation.signs 8 0x32644293926364926392439293624291)) = box18909_13_gram261_run32 := by decide +kernel

private theorem box18909_13_gram261_run : box18909_13_gram257_right.bind (run row18909Orientation.signs 40 0x3264429392636492639243929362429192516431923163214321213032104296219561946453639243926152653291324291925142519231213032106395219363925491539192519231639021303210) = box18909_13_gram261_run32 :=
  run_from_eq row18909Orientation.signs 32 8 0x3264429392636492639243929362429192516431923163214321213032104296219561946453639243926152653291324291925142519231213032106395219363925491539192519231639021303210 box18909_13_gram261_run0_eq (box18909_13_gram261_run32_eq)

def box18909_13_gram261 : Tree 12 := .close 40 0x3264429392636492639243929362429192516431923163214321213032104296219561946453639243926152653291324291925142519231213032106395219363925491539192519231639021303210
private theorem box18909_13_gram261_checked : box18909_13_gram261.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram257_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram261_run (by decide +kernel)

def box18909_13_gram257 : Tree 12 := .split 32 0x21939251905192312130321021936052925121303210219392519231502121303210219392519231213032102193925121303210219392519231903121303210 5 9 (116851091298813) box18909_13_gram258 box18909_13_gram261
private theorem box18909_13_gram257_checked : box18909_13_gram257.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram256_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram257_run box18909_13_gram257_left_eq box18909_13_gram257_right_eq box18909_13_gram258_checked box18909_13_gram261_checked

private def box18909_13_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram256_right.bind (run row18909Orientation.signs 16 0x9532329192519231932153212130321021939253539132919251923121303210))).map Grid.toRows)
private def box18909_13_gram262_run0 : Option (Grid 12) := box18909_13_gram262_run0Rows.map Grid.ofRows
private theorem box18909_13_gram262_run0_eq : (box18909_13_gram256_right.bind (run row18909Orientation.signs 16 0x9532329192519231932153212130321021939253539132919251923121303210)) = box18909_13_gram262_run0 := by decide +kernel

private theorem box18909_13_gram262_run : box18909_13_gram256_right.bind (run row18909Orientation.signs 16 0x9532329192519231932153212130321021939253539132919251923121303210) = box18909_13_gram262_run0 :=
  box18909_13_gram262_run0_eq

def box18909_13_gram262 : Tree 12 := .close 16 0x9532329192519231932153212130321021939253539132919251923121303210
private theorem box18909_13_gram262_checked : box18909_13_gram262.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram256_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram262_run (by decide +kernel)

def box18909_13_gram256 : Tree 12 := .split 3 0x219392519051 3 9 (-50342003818984) box18909_13_gram257 box18909_13_gram262
private theorem box18909_13_gram256_checked : box18909_13_gram256.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram254_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram256_run box18909_13_gram256_left_eq box18909_13_gram256_right_eq box18909_13_gram257_checked box18909_13_gram262_checked

def box18909_13_gram254 : Tree 12 := .split 0 0x0 1 9 (56644980149177) box18909_13_gram255 box18909_13_gram256
private theorem box18909_13_gram254_checked : box18909_13_gram254.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram240_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram254_run box18909_13_gram254_left_eq box18909_13_gram254_right_eq box18909_13_gram255_checked box18909_13_gram256_checked

def box18909_13_gram240 : Tree 12 := .split 0 0x0 5 9 (101132797984009) box18909_13_gram241 box18909_13_gram254
theorem box18909_13_gram240_checked : box18909_13_gram240.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram192_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram240_run box18909_13_gram240_left_eq box18909_13_gram240_right_eq box18909_13_gram241_checked box18909_13_gram254_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
