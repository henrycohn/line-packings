module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

/-! # Gram checks for row 19941 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_30_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram437_right.bind (run row19941Orientation.signs 2 0xa9b4a1b4))).map Grid.toRows)
private def box19941_30_gram453_run0 : Option (Grid 12) := box19941_30_gram453_run0Rows.map Grid.ofRows
private theorem box19941_30_gram453_run0_eq : (box19941_30_gram437_right.bind (run row19941Orientation.signs 2 0xa9b4a1b4)) = box19941_30_gram453_run0 := by decide +kernel

private theorem box19941_30_gram453_run : box19941_30_gram437_right.bind (run row19941Orientation.signs 2 0xa9b4a1b4) = box19941_30_gram453_run0 :=
  box19941_30_gram453_run0_eq

private def box19941_30_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram453_run0 0 0 3 11 (-97240534856991) false).map Grid.toRows)
private def box19941_30_gram453_left : Option (Grid 12) := box19941_30_gram453_leftRows.map Grid.ofRows
private theorem box19941_30_gram453_left_eq : splitChild? row19941Orientation.signs box19941_30_gram453_run0 0 0 3 11 (-97240534856991) false = box19941_30_gram453_left := by decide +kernel

private def box19941_30_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram453_run0 0 0 3 11 (-97240534856991) true).map Grid.toRows)
private def box19941_30_gram453_right : Option (Grid 12) := box19941_30_gram453_rightRows.map Grid.ofRows
private theorem box19941_30_gram453_right_eq : splitChild? row19941Orientation.signs box19941_30_gram453_run0 0 0 3 11 (-97240534856991) true = box19941_30_gram453_right := by decide +kernel

private def box19941_30_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram453_left.bind (run row19941Orientation.signs 32 0x74ba63b864a761b4b97491746152653264b1b6919761b74174ba63b861b4b9746152653264b1b691b74174ba63b8b6a764a761b4b974a67491746152653264b1b691b74174ba63b89174b69161526532b74174ba63b8b6a764a797b4b691b74174bab974a67491746152653264b1b74174ba63b8b6a786a797b4615365b29081b671b74174bab741904174ba9174a8b3b073b74174ba63b8a3b797b491a4a974a6747081b74174ba71ba87b381b3b671b731))).map Grid.toRows)
private def box19941_30_gram454_run0 : Option (Grid 12) := box19941_30_gram454_run0Rows.map Grid.ofRows
private theorem box19941_30_gram454_run0_eq : (box19941_30_gram453_left.bind (run row19941Orientation.signs 32 0x74ba63b864a761b4b97491746152653264b1b6919761b74174ba63b861b4b9746152653264b1b691b74174ba63b8b6a764a761b4b974a67491746152653264b1b691b74174ba63b89174b69161526532b74174ba63b8b6a764a797b4b691b74174bab974a67491746152653264b1b74174ba63b8b6a786a797b4615365b29081b671b74174bab741904174ba9174a8b3b073b74174ba63b8a3b797b491a4a974a6747081b74174ba71ba87b381b3b671b731)) = box19941_30_gram454_run0 := by decide +kernel

private def box19941_30_gram454_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram454_run0.bind (run row19941Orientation.signs 32 0x74ba63b864a761b4b97491746152653264b1b6919761b74174ba63b861b4b9746152653264b1b691b74174ba63b8b6a764a761b4b974a67491746152653264b1b691b74174ba63b89174b69161526532b74174ba63b8b6a764a797b4b691b74174bab974a67491746152653264b1b74174ba))).map Grid.toRows)
private def box19941_30_gram454_run32 : Option (Grid 12) := box19941_30_gram454_run32Rows.map Grid.ofRows
private theorem box19941_30_gram454_run32_eq : (box19941_30_gram454_run0.bind (run row19941Orientation.signs 32 0x74ba63b864a761b4b97491746152653264b1b6919761b74174ba63b861b4b9746152653264b1b691b74174ba63b8b6a764a761b4b974a67491746152653264b1b691b74174ba63b89174b69161526532b74174ba63b8b6a764a797b4b691b74174bab974a67491746152653264b1b74174ba)) = box19941_30_gram454_run32 := by decide +kernel

private def box19941_30_gram454_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram454_run32.bind (run row19941Orientation.signs 25 0x74ba63b864a761b4b97491746152653264b1b6919761b74174ba63b861b4b9746152653264b1b691b74174ba63b8b6a764a7))).map Grid.toRows)
private def box19941_30_gram454_run64 : Option (Grid 12) := box19941_30_gram454_run64Rows.map Grid.ofRows
private theorem box19941_30_gram454_run64_eq : (box19941_30_gram454_run32.bind (run row19941Orientation.signs 25 0x74ba63b864a761b4b97491746152653264b1b6919761b74174ba63b861b4b9746152653264b1b691b74174ba63b8b6a764a7)) = box19941_30_gram454_run64 := by decide +kernel

private theorem box19941_30_gram454_run : box19941_30_gram453_left.bind (run row19941Orientation.signs 89 0x74ba63b864a761b4b97491746152653264b1b6919761b74174ba63b861b4b9746152653264b1b691b74174ba63b8b6a764a761b4b974a67491746152653264b1b691b74174ba63b89174b69161526532b74174ba63b8b6a764a797b4b691b74174bab974a67491746152653264b1b74174ba63b8b6a786a797b4615365b29081b671b74174bab741904174ba9174a8b3b073b74174ba63b8a3b797b491a4a974a6747081b74174ba71ba87b381b3b671b731) = box19941_30_gram454_run64 :=
  run_from_eq row19941Orientation.signs 32 57 0x74ba63b864a761b4b97491746152653264b1b6919761b74174ba63b861b4b9746152653264b1b691b74174ba63b8b6a764a761b4b974a67491746152653264b1b691b74174ba63b89174b69161526532b74174ba63b8b6a764a797b4b691b74174bab974a67491746152653264b1b74174ba63b8b6a786a797b4615365b29081b671b74174bab741904174ba9174a8b3b073b74174ba63b8a3b797b491a4a974a6747081b74174ba71ba87b381b3b671b731 box19941_30_gram454_run0_eq (run_from_eq row19941Orientation.signs 32 25 0x74ba63b864a761b4b97491746152653264b1b6919761b74174ba63b861b4b9746152653264b1b691b74174ba63b8b6a764a761b4b974a67491746152653264b1b691b74174ba63b89174b69161526532b74174ba63b8b6a764a797b4b691b74174bab974a67491746152653264b1b74174ba box19941_30_gram454_run32_eq (box19941_30_gram454_run64_eq))

private def box19941_30_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram454_run64 0 0 1 11 (108467895340888) false).map Grid.toRows)
private def box19941_30_gram454_left : Option (Grid 12) := box19941_30_gram454_leftRows.map Grid.ofRows
private theorem box19941_30_gram454_left_eq : splitChild? row19941Orientation.signs box19941_30_gram454_run64 0 0 1 11 (108467895340888) false = box19941_30_gram454_left := by decide +kernel

private def box19941_30_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram454_run64 0 0 1 11 (108467895340888) true).map Grid.toRows)
private def box19941_30_gram454_right : Option (Grid 12) := box19941_30_gram454_rightRows.map Grid.ofRows
private theorem box19941_30_gram454_right_eq : splitChild? row19941Orientation.signs box19941_30_gram454_run64 0 0 1 11 (108467895340888) true = box19941_30_gram454_right := by decide +kernel

private def box19941_30_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram454_left.bind (run row19941Orientation.signs 32 0x40baa096a076a6749074a964605264b1b691b091a9719761502121306120321074bab6a764a7219661b46094b9749174907490626152653264b192b1b691639160819761a051b741403174ba61b993b8b6a764a7b265b974a6749174807361526532b691869197614351b741703174ba71ba63b8a1b461b4b974917487b3615260526532a5b164b154b143b150b1b6919761b741))).map Grid.toRows)
private def box19941_30_gram455_run0 : Option (Grid 12) := box19941_30_gram455_run0Rows.map Grid.ofRows
private theorem box19941_30_gram455_run0_eq : (box19941_30_gram454_left.bind (run row19941Orientation.signs 32 0x40baa096a076a6749074a964605264b1b691b091a9719761502121306120321074bab6a764a7219661b46094b9749174907490626152653264b192b1b691639160819761a051b741403174ba61b993b8b6a764a7b265b974a6749174807361526532b691869197614351b741703174ba71ba63b8a1b461b4b974917487b3615260526532a5b164b154b143b150b1b6919761b741)) = box19941_30_gram455_run0 := by decide +kernel

private def box19941_30_gram455_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram455_run0.bind (run row19941Orientation.signs 32 0x40baa096a076a6749074a964605264b1b691b091a9719761502121306120321074bab6a764a7219661b46094b9749174907490626152653264b192b1b691639160819761a051b741403174ba61b993b8b6a764a7))).map Grid.toRows)
private def box19941_30_gram455_run32 : Option (Grid 12) := box19941_30_gram455_run32Rows.map Grid.ofRows
private theorem box19941_30_gram455_run32_eq : (box19941_30_gram455_run0.bind (run row19941Orientation.signs 32 0x40baa096a076a6749074a964605264b1b691b091a9719761502121306120321074bab6a764a7219661b46094b9749174907490626152653264b192b1b691639160819761a051b741403174ba61b993b8b6a764a7)) = box19941_30_gram455_run32 := by decide +kernel

private def box19941_30_gram455_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram455_run32.bind (run row19941Orientation.signs 10 0x40baa096a076a6749074a964605264b1b691b091))).map Grid.toRows)
private def box19941_30_gram455_run64 : Option (Grid 12) := box19941_30_gram455_run64Rows.map Grid.ofRows
private theorem box19941_30_gram455_run64_eq : (box19941_30_gram455_run32.bind (run row19941Orientation.signs 10 0x40baa096a076a6749074a964605264b1b691b091)) = box19941_30_gram455_run64 := by decide +kernel

private theorem box19941_30_gram455_run : box19941_30_gram454_left.bind (run row19941Orientation.signs 74 0x40baa096a076a6749074a964605264b1b691b091a9719761502121306120321074bab6a764a7219661b46094b9749174907490626152653264b192b1b691639160819761a051b741403174ba61b993b8b6a764a7b265b974a6749174807361526532b691869197614351b741703174ba71ba63b8a1b461b4b974917487b3615260526532a5b164b154b143b150b1b6919761b741) = box19941_30_gram455_run64 :=
  run_from_eq row19941Orientation.signs 32 42 0x40baa096a076a6749074a964605264b1b691b091a9719761502121306120321074bab6a764a7219661b46094b9749174907490626152653264b192b1b691639160819761a051b741403174ba61b993b8b6a764a7b265b974a6749174807361526532b691869197614351b741703174ba71ba63b8a1b461b4b974917487b3615260526532a5b164b154b143b150b1b6919761b741 box19941_30_gram455_run0_eq (run_from_eq row19941Orientation.signs 32 10 0x40baa096a076a6749074a964605264b1b691b091a9719761502121306120321074bab6a764a7219661b46094b9749174907490626152653264b192b1b691639160819761a051b741403174ba61b993b8b6a764a7 box19941_30_gram455_run32_eq (box19941_30_gram455_run64_eq))

def box19941_30_gram455 : Tree 12 := .close 74 0x40baa096a076a6749074a964605264b1b691b091a9719761502121306120321074bab6a764a7219661b46094b9749174907490626152653264b192b1b691639160819761a051b741403174ba61b993b8b6a764a7b265b974a6749174807361526532b691869197614351b741703174ba71ba63b8a1b461b4b974917487b3615260526532a5b164b154b143b150b1b6919761b741
private theorem box19941_30_gram455_checked : box19941_30_gram455.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram454_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram455_run (by decide +kernel)

private def box19941_30_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram454_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_30_gram456_run0 : Option (Grid 12) := box19941_30_gram456_run0Rows.map Grid.ofRows
private theorem box19941_30_gram456_run0_eq : (box19941_30_gram454_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_30_gram456_run0 := by decide +kernel

private theorem box19941_30_gram456_run : box19941_30_gram454_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_30_gram456_run0 :=
  box19941_30_gram456_run0_eq

def box19941_30_gram456 : Tree 12 := .close 1 0xb031
private theorem box19941_30_gram456_checked : box19941_30_gram456.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram454_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram456_run (by decide +kernel)

def box19941_30_gram454 : Tree 12 := .split 89 0x74ba63b864a761b4b97491746152653264b1b6919761b74174ba63b861b4b9746152653264b1b691b74174ba63b8b6a764a761b4b974a67491746152653264b1b691b74174ba63b89174b69161526532b74174ba63b8b6a764a797b4b691b74174bab974a67491746152653264b1b74174ba63b8b6a786a797b4615365b29081b671b74174bab741904174ba9174a8b3b073b74174ba63b8a3b797b491a4a974a6747081b74174ba71ba87b381b3b671b731 1 11 (108467895340888) box19941_30_gram455 box19941_30_gram456
private theorem box19941_30_gram454_checked : box19941_30_gram454.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram453_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram454_run box19941_30_gram454_left_eq box19941_30_gram454_right_eq box19941_30_gram455_checked box19941_30_gram456_checked

private def box19941_30_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram453_right.bind (run row19941Orientation.signs 1 0xb253))).map Grid.toRows)
private def box19941_30_gram457_run0 : Option (Grid 12) := box19941_30_gram457_run0Rows.map Grid.ofRows
private theorem box19941_30_gram457_run0_eq : (box19941_30_gram453_right.bind (run row19941Orientation.signs 1 0xb253)) = box19941_30_gram457_run0 := by decide +kernel

private theorem box19941_30_gram457_run : box19941_30_gram453_right.bind (run row19941Orientation.signs 1 0xb253) = box19941_30_gram457_run0 :=
  box19941_30_gram457_run0_eq

private def box19941_30_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram457_run0 0 0 1 11 (108467895340888) false).map Grid.toRows)
private def box19941_30_gram457_left : Option (Grid 12) := box19941_30_gram457_leftRows.map Grid.ofRows
private theorem box19941_30_gram457_left_eq : splitChild? row19941Orientation.signs box19941_30_gram457_run0 0 0 1 11 (108467895340888) false = box19941_30_gram457_left := by decide +kernel

private def box19941_30_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram457_run0 0 0 1 11 (108467895340888) true).map Grid.toRows)
private def box19941_30_gram457_right : Option (Grid 12) := box19941_30_gram457_rightRows.map Grid.ofRows
private theorem box19941_30_gram457_right_eq : splitChild? row19941Orientation.signs box19941_30_gram457_run0 0 0 1 11 (108467895340888) true = box19941_30_gram457_right := by decide +kernel

private def box19941_30_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram457_left.bind (run row19941Orientation.signs 32 0x61bab6a761a7a67575b4a5b3b653a653615353626152b6326532b671b74175316320321074ba21b5a354b25353624351b7412130321074ba21b5b754b253536260526532a5b165715021213063206120321075ba74ba21b5a1b4a5b154b1b731))).map Grid.toRows)
private def box19941_30_gram458_run0 : Option (Grid 12) := box19941_30_gram458_run0Rows.map Grid.ofRows
private theorem box19941_30_gram458_run0_eq : (box19941_30_gram457_left.bind (run row19941Orientation.signs 32 0x61bab6a761a7a67575b4a5b3b653a653615353626152b6326532b671b74175316320321074ba21b5a354b25353624351b7412130321074ba21b5b754b253536260526532a5b165715021213063206120321075ba74ba21b5a1b4a5b154b1b731)) = box19941_30_gram458_run0 := by decide +kernel

private def box19941_30_gram458_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram458_run0.bind (run row19941Orientation.signs 16 0x61bab6a761a7a67575b4a5b3b653a653615353626152b6326532b671b7417531))).map Grid.toRows)
private def box19941_30_gram458_run32 : Option (Grid 12) := box19941_30_gram458_run32Rows.map Grid.ofRows
private theorem box19941_30_gram458_run32_eq : (box19941_30_gram458_run0.bind (run row19941Orientation.signs 16 0x61bab6a761a7a67575b4a5b3b653a653615353626152b6326532b671b7417531)) = box19941_30_gram458_run32 := by decide +kernel

private theorem box19941_30_gram458_run : box19941_30_gram457_left.bind (run row19941Orientation.signs 48 0x61bab6a761a7a67575b4a5b3b653a653615353626152b6326532b671b74175316320321074ba21b5a354b25353624351b7412130321074ba21b5b754b253536260526532a5b165715021213063206120321075ba74ba21b5a1b4a5b154b1b731) = box19941_30_gram458_run32 :=
  run_from_eq row19941Orientation.signs 32 16 0x61bab6a761a7a67575b4a5b3b653a653615353626152b6326532b671b74175316320321074ba21b5a354b25353624351b7412130321074ba21b5b754b253536260526532a5b165715021213063206120321075ba74ba21b5a1b4a5b154b1b731 box19941_30_gram458_run0_eq (box19941_30_gram458_run32_eq)

def box19941_30_gram458 : Tree 12 := .close 48 0x61bab6a761a7a67575b4a5b3b653a653615353626152b6326532b671b74175316320321074ba21b5a354b25353624351b7412130321074ba21b5b754b253536260526532a5b165715021213063206120321075ba74ba21b5a1b4a5b154b1b731
private theorem box19941_30_gram458_checked : box19941_30_gram458.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram457_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram458_run (by decide +kernel)

private def box19941_30_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram457_right.bind (run row19941Orientation.signs 32 0x6052604265b142b1b6a1b2919261403150212130321043ba4296a1962196a675a36575b461b4b653a6536152653264b163b021303210b6a76497219661b4b974a974917460b39783b6536152653264b192b1b74174ba93b863b8b6a764a761b4b974a674917487b39783b63264b1b671b74174ba93b863b8b6a7b97487b3a653615361526532b671b74174ba63b8a3b7b073b671b74174ba6571b74174ba71ba70b491a4a9744351b74174baa1b475a4a5b154b1b051b731))).map Grid.toRows)
private def box19941_30_gram459_run0 : Option (Grid 12) := box19941_30_gram459_run0Rows.map Grid.ofRows
private theorem box19941_30_gram459_run0_eq : (box19941_30_gram457_right.bind (run row19941Orientation.signs 32 0x6052604265b142b1b6a1b2919261403150212130321043ba4296a1962196a675a36575b461b4b653a6536152653264b163b021303210b6a76497219661b4b974a974917460b39783b6536152653264b192b1b74174ba93b863b8b6a764a761b4b974a674917487b39783b63264b1b671b74174ba93b863b8b6a7b97487b3a653615361526532b671b74174ba63b8a3b7b073b671b74174ba6571b74174ba71ba70b491a4a9744351b74174baa1b475a4a5b154b1b051b731)) = box19941_30_gram459_run0 := by decide +kernel

private def box19941_30_gram459_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram459_run0.bind (run row19941Orientation.signs 32 0x6052604265b142b1b6a1b2919261403150212130321043ba4296a1962196a675a36575b461b4b653a6536152653264b163b021303210b6a76497219661b4b974a974917460b39783b6536152653264b192b1b74174ba93b863b8b6a764a761b4b974a674917487b39783b63264b1b671b74174ba93b863b8))).map Grid.toRows)
private def box19941_30_gram459_run32 : Option (Grid 12) := box19941_30_gram459_run32Rows.map Grid.ofRows
private theorem box19941_30_gram459_run32_eq : (box19941_30_gram459_run0.bind (run row19941Orientation.signs 32 0x6052604265b142b1b6a1b2919261403150212130321043ba4296a1962196a675a36575b461b4b653a6536152653264b163b021303210b6a76497219661b4b974a974917460b39783b6536152653264b192b1b74174ba93b863b8b6a764a761b4b974a674917487b39783b63264b1b671b74174ba93b863b8)) = box19941_30_gram459_run32 := by decide +kernel

private def box19941_30_gram459_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram459_run32.bind (run row19941Orientation.signs 28 0x6052604265b142b1b6a1b2919261403150212130321043ba4296a1962196a675a36575b461b4b653a6536152653264b163b021303210b6a7))).map Grid.toRows)
private def box19941_30_gram459_run64 : Option (Grid 12) := box19941_30_gram459_run64Rows.map Grid.ofRows
private theorem box19941_30_gram459_run64_eq : (box19941_30_gram459_run32.bind (run row19941Orientation.signs 28 0x6052604265b142b1b6a1b2919261403150212130321043ba4296a1962196a675a36575b461b4b653a6536152653264b163b021303210b6a7)) = box19941_30_gram459_run64 := by decide +kernel

private theorem box19941_30_gram459_run : box19941_30_gram457_right.bind (run row19941Orientation.signs 92 0x6052604265b142b1b6a1b2919261403150212130321043ba4296a1962196a675a36575b461b4b653a6536152653264b163b021303210b6a76497219661b4b974a974917460b39783b6536152653264b192b1b74174ba93b863b8b6a764a761b4b974a674917487b39783b63264b1b671b74174ba93b863b8b6a7b97487b3a653615361526532b671b74174ba63b8a3b7b073b671b74174ba6571b74174ba71ba70b491a4a9744351b74174baa1b475a4a5b154b1b051b731) = box19941_30_gram459_run64 :=
  run_from_eq row19941Orientation.signs 32 60 0x6052604265b142b1b6a1b2919261403150212130321043ba4296a1962196a675a36575b461b4b653a6536152653264b163b021303210b6a76497219661b4b974a974917460b39783b6536152653264b192b1b74174ba93b863b8b6a764a761b4b974a674917487b39783b63264b1b671b74174ba93b863b8b6a7b97487b3a653615361526532b671b74174ba63b8a3b7b073b671b74174ba6571b74174ba71ba70b491a4a9744351b74174baa1b475a4a5b154b1b051b731 box19941_30_gram459_run0_eq (run_from_eq row19941Orientation.signs 32 28 0x6052604265b142b1b6a1b2919261403150212130321043ba4296a1962196a675a36575b461b4b653a6536152653264b163b021303210b6a76497219661b4b974a974917460b39783b6536152653264b192b1b74174ba93b863b8b6a764a761b4b974a674917487b39783b63264b1b671b74174ba93b863b8 box19941_30_gram459_run32_eq (box19941_30_gram459_run64_eq))

def box19941_30_gram459 : Tree 12 := .close 92 0x6052604265b142b1b6a1b2919261403150212130321043ba4296a1962196a675a36575b461b4b653a6536152653264b163b021303210b6a76497219661b4b974a974917460b39783b6536152653264b192b1b74174ba93b863b8b6a764a761b4b974a674917487b39783b63264b1b671b74174ba93b863b8b6a7b97487b3a653615361526532b671b74174ba63b8a3b7b073b671b74174ba6571b74174ba71ba70b491a4a9744351b74174baa1b475a4a5b154b1b051b731
private theorem box19941_30_gram459_checked : box19941_30_gram459.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram457_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram459_run (by decide +kernel)

def box19941_30_gram457 : Tree 12 := .split 1 0xb253 1 11 (108467895340888) box19941_30_gram458 box19941_30_gram459
private theorem box19941_30_gram457_checked : box19941_30_gram457.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram453_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram457_run box19941_30_gram457_left_eq box19941_30_gram457_right_eq box19941_30_gram458_checked box19941_30_gram459_checked

def box19941_30_gram453 : Tree 12 := .split 2 0xa9b4a1b4 3 11 (-97240534856991) box19941_30_gram454 box19941_30_gram457
theorem box19941_30_gram453_checked : box19941_30_gram453.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram437_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram453_run box19941_30_gram453_left_eq box19941_30_gram453_right_eq box19941_30_gram454_checked box19941_30_gram457_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
