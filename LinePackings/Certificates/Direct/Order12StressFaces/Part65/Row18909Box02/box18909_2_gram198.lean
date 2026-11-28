module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box02.Bounds

/-! # Gram checks for row 18909 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_2_gram198_run : box18909_2_gram182_right.bind (run row18909Orientation.signs 0 0x0) = box18909_2_gram182_right :=
  run_from_zero row18909Orientation.signs 0 box18909_2_gram182_right

private def box18909_2_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram182_right 0 0 5 9 (163210338395993) false).map Grid.toRows)
private def box18909_2_gram198_left : Option (Grid 12) := box18909_2_gram198_leftRows.map Grid.ofRows
private theorem box18909_2_gram198_left_eq : splitChild? row18909Orientation.signs box18909_2_gram182_right 0 0 5 9 (163210338395993) false = box18909_2_gram198_left := by decide +kernel

private def box18909_2_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram182_right 0 0 5 9 (163210338395993) true).map Grid.toRows)
private def box18909_2_gram198_right : Option (Grid 12) := box18909_2_gram198_rightRows.map Grid.ofRows
private theorem box18909_2_gram198_right_eq : splitChild? row18909Orientation.signs box18909_2_gram182_right 0 0 5 9 (163210338395993) true = box18909_2_gram198_right := by decide +kernel

private def box18909_2_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram198_left.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
private def box18909_2_gram199_run0 : Option (Grid 12) := box18909_2_gram199_run0Rows.map Grid.ofRows
private theorem box18909_2_gram199_run0_eq : (box18909_2_gram198_left.bind (run row18909Orientation.signs 1 0x9051)) = box18909_2_gram199_run0 := by decide +kernel

private theorem box18909_2_gram199_run : box18909_2_gram198_left.bind (run row18909Orientation.signs 1 0x9051) = box18909_2_gram199_run0 :=
  box18909_2_gram199_run0_eq

private def box18909_2_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram199_run0 0 0 1 9 (109390982763004) false).map Grid.toRows)
private def box18909_2_gram199_left : Option (Grid 12) := box18909_2_gram199_leftRows.map Grid.ofRows
private theorem box18909_2_gram199_left_eq : splitChild? row18909Orientation.signs box18909_2_gram199_run0 0 0 1 9 (109390982763004) false = box18909_2_gram199_left := by decide +kernel

private def box18909_2_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram199_run0 0 0 1 9 (109390982763004) true).map Grid.toRows)
private def box18909_2_gram199_right : Option (Grid 12) := box18909_2_gram199_rightRows.map Grid.ofRows
private theorem box18909_2_gram199_right_eq : splitChild? row18909Orientation.signs box18909_2_gram199_run0 0 0 1 9 (109390982763004) true = box18909_2_gram199_right := by decide +kernel

private def box18909_2_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram199_left.bind (run row18909Orientation.signs 28 0x4296219392532130321021939253923121303210219392532130321021939253213032102193925321303210219392534231439554919031))).map Grid.toRows)
private def box18909_2_gram200_run0 : Option (Grid 12) := box18909_2_gram200_run0Rows.map Grid.ofRows
private theorem box18909_2_gram200_run0_eq : (box18909_2_gram199_left.bind (run row18909Orientation.signs 28 0x4296219392532130321021939253923121303210219392532130321021939253213032102193925321303210219392534231439554919031)) = box18909_2_gram200_run0 := by decide +kernel

private theorem box18909_2_gram200_run : box18909_2_gram199_left.bind (run row18909Orientation.signs 28 0x4296219392532130321021939253923121303210219392532130321021939253213032102193925321303210219392534231439554919031) = box18909_2_gram200_run0 :=
  box18909_2_gram200_run0_eq

private def box18909_2_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram200_run0 0 0 3 9 (-39396362540815) false).map Grid.toRows)
private def box18909_2_gram200_left : Option (Grid 12) := box18909_2_gram200_leftRows.map Grid.ofRows
private theorem box18909_2_gram200_left_eq : splitChild? row18909Orientation.signs box18909_2_gram200_run0 0 0 3 9 (-39396362540815) false = box18909_2_gram200_left := by decide +kernel

private def box18909_2_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram200_run0 0 0 3 9 (-39396362540815) true).map Grid.toRows)
private def box18909_2_gram200_right : Option (Grid 12) := box18909_2_gram200_rightRows.map Grid.ofRows
private theorem box18909_2_gram200_right_eq : splitChild? row18909Orientation.signs box18909_2_gram200_run0 0 0 3 9 (-39396362540815) true = box18909_2_gram200_right := by decide +kernel

private def box18909_2_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram200_left.bind (run row18909Orientation.signs 32 0x61526532639163212130321021966194615265326391645121303210619421939253615265326391643192316390213032106194219392536492609261526052653290519231423150216390213032104296219392536052439190519231502121303210219392534392321042966395659321939253))).map Grid.toRows)
private def box18909_2_gram201_run0 : Option (Grid 12) := box18909_2_gram201_run0Rows.map Grid.ofRows
private theorem box18909_2_gram201_run0_eq : (box18909_2_gram200_left.bind (run row18909Orientation.signs 32 0x61526532639163212130321021966194615265326391645121303210619421939253615265326391643192316390213032106194219392536492609261526052653290519231423150216390213032104296219392536052439190519231502121303210219392534392321042966395659321939253)) = box18909_2_gram201_run0 := by decide +kernel

private def box18909_2_gram201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram201_run0.bind (run row18909Orientation.signs 27 0x615265326391632121303210219661946152653263916451213032106194219392536152653263916431923163902130321061942193))).map Grid.toRows)
private def box18909_2_gram201_run32 : Option (Grid 12) := box18909_2_gram201_run32Rows.map Grid.ofRows
private theorem box18909_2_gram201_run32_eq : (box18909_2_gram201_run0.bind (run row18909Orientation.signs 27 0x615265326391632121303210219661946152653263916451213032106194219392536152653263916431923163902130321061942193)) = box18909_2_gram201_run32 := by decide +kernel

private theorem box18909_2_gram201_run : box18909_2_gram200_left.bind (run row18909Orientation.signs 59 0x61526532639163212130321021966194615265326391645121303210619421939253615265326391643192316390213032106194219392536492609261526052653290519231423150216390213032104296219392536052439190519231502121303210219392534392321042966395659321939253) = box18909_2_gram201_run32 :=
  run_from_eq row18909Orientation.signs 32 27 0x61526532639163212130321021966194615265326391645121303210619421939253615265326391643192316390213032106194219392536492609261526052653290519231423150216390213032104296219392536052439190519231502121303210219392534392321042966395659321939253 box18909_2_gram201_run0_eq (box18909_2_gram201_run32_eq)

def box18909_2_gram201 : Tree 12 := .close 59 0x61526532639163212130321021966194615265326391645121303210619421939253615265326391643192316390213032106194219392536492609261526052653290519231423150216390213032104296219392536052439190519231502121303210219392534392321042966395659321939253
private theorem box18909_2_gram201_checked : box18909_2_gram201.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram200_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram201_run (by decide +kernel)

private def box18909_2_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram200_right.bind (run row18909Orientation.signs 15 0x219661946493619392536392439291325391429132919231639021303210))).map Grid.toRows)
private def box18909_2_gram202_run0 : Option (Grid 12) := box18909_2_gram202_run0Rows.map Grid.ofRows
private theorem box18909_2_gram202_run0_eq : (box18909_2_gram200_right.bind (run row18909Orientation.signs 15 0x219661946493619392536392439291325391429132919231639021303210)) = box18909_2_gram202_run0 := by decide +kernel

private theorem box18909_2_gram202_run : box18909_2_gram200_right.bind (run row18909Orientation.signs 15 0x219661946493619392536392439291325391429132919231639021303210) = box18909_2_gram202_run0 :=
  box18909_2_gram202_run0_eq

def box18909_2_gram202 : Tree 12 := .close 15 0x219661946493619392536392439291325391429132919231639021303210
private theorem box18909_2_gram202_checked : box18909_2_gram202.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram200_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram202_run (by decide +kernel)

def box18909_2_gram200 : Tree 12 := .split 28 0x4296219392532130321021939253923121303210219392532130321021939253213032102193925321303210219392534231439554919031 3 9 (-39396362540815) box18909_2_gram201 box18909_2_gram202
private theorem box18909_2_gram200_checked : box18909_2_gram200.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram199_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram200_run box18909_2_gram200_left_eq box18909_2_gram200_right_eq box18909_2_gram201_checked box18909_2_gram202_checked

private def box18909_2_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram199_right.bind (run row18909Orientation.signs 10 0x9174749191747491435191747491549143717194))).map Grid.toRows)
private def box18909_2_gram203_run0 : Option (Grid 12) := box18909_2_gram203_run0Rows.map Grid.ofRows
private theorem box18909_2_gram203_run0_eq : (box18909_2_gram199_right.bind (run row18909Orientation.signs 10 0x9174749191747491435191747491549143717194)) = box18909_2_gram203_run0 := by decide +kernel

private theorem box18909_2_gram203_run : box18909_2_gram199_right.bind (run row18909Orientation.signs 10 0x9174749191747491435191747491549143717194) = box18909_2_gram203_run0 :=
  box18909_2_gram203_run0_eq

private def box18909_2_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram203_run0 0 0 3 9 (-39396362540815) false).map Grid.toRows)
private def box18909_2_gram203_left : Option (Grid 12) := box18909_2_gram203_leftRows.map Grid.ofRows
private theorem box18909_2_gram203_left_eq : splitChild? row18909Orientation.signs box18909_2_gram203_run0 0 0 3 9 (-39396362540815) false = box18909_2_gram203_left := by decide +kernel

private def box18909_2_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram203_run0 0 0 3 9 (-39396362540815) true).map Grid.toRows)
private def box18909_2_gram203_right : Option (Grid 12) := box18909_2_gram203_rightRows.map Grid.ofRows
private theorem box18909_2_gram203_right_eq : splitChild? row18909Orientation.signs box18909_2_gram203_run0 0 0 3 9 (-39396362540815) true = box18909_2_gram203_right := by decide +kernel

private def box18909_2_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram203_left.bind (run row18909Orientation.signs 6 0xa195a971a195a971a1956593))).map Grid.toRows)
private def box18909_2_gram204_run0 : Option (Grid 12) := box18909_2_gram204_run0Rows.map Grid.ofRows
private theorem box18909_2_gram204_run0_eq : (box18909_2_gram203_left.bind (run row18909Orientation.signs 6 0xa195a971a195a971a1956593)) = box18909_2_gram204_run0 := by decide +kernel

private theorem box18909_2_gram204_run : box18909_2_gram203_left.bind (run row18909Orientation.signs 6 0xa195a971a195a971a1956593) = box18909_2_gram204_run0 :=
  box18909_2_gram204_run0_eq

private def box18909_2_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram204_run0 0 0 5 9 (145302111423694) false).map Grid.toRows)
private def box18909_2_gram204_left : Option (Grid 12) := box18909_2_gram204_leftRows.map Grid.ofRows
private theorem box18909_2_gram204_left_eq : splitChild? row18909Orientation.signs box18909_2_gram204_run0 0 0 5 9 (145302111423694) false = box18909_2_gram204_left := by decide +kernel

private def box18909_2_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram204_run0 0 0 5 9 (145302111423694) true).map Grid.toRows)
private def box18909_2_gram204_right : Option (Grid 12) := box18909_2_gram204_rightRows.map Grid.ofRows
private theorem box18909_2_gram204_right_eq : splitChild? row18909Orientation.signs box18909_2_gram204_run0 0 0 5 9 (145302111423694) true = box18909_2_gram204_right := by decide +kernel

private def box18909_2_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram204_left.bind (run row18909Orientation.signs 15 0x4031a19565324391a9716390729063954395a19572937093925354919051))).map Grid.toRows)
private def box18909_2_gram205_run0 : Option (Grid 12) := box18909_2_gram205_run0Rows.map Grid.ofRows
private theorem box18909_2_gram205_run0_eq : (box18909_2_gram204_left.bind (run row18909Orientation.signs 15 0x4031a19565324391a9716390729063954395a19572937093925354919051)) = box18909_2_gram205_run0 := by decide +kernel

private theorem box18909_2_gram205_run : box18909_2_gram204_left.bind (run row18909Orientation.signs 15 0x4031a19565324391a9716390729063954395a19572937093925354919051) = box18909_2_gram205_run0 :=
  box18909_2_gram205_run0_eq

private def box18909_2_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram205_run0 0 0 1 9 (121941821006333) false).map Grid.toRows)
private def box18909_2_gram205_left : Option (Grid 12) := box18909_2_gram205_leftRows.map Grid.ofRows
private theorem box18909_2_gram205_left_eq : splitChild? row18909Orientation.signs box18909_2_gram205_run0 0 0 1 9 (121941821006333) false = box18909_2_gram205_left := by decide +kernel

private def box18909_2_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram205_run0 0 0 1 9 (121941821006333) true).map Grid.toRows)
private def box18909_2_gram205_right : Option (Grid 12) := box18909_2_gram205_rightRows.map Grid.ofRows
private theorem box18909_2_gram205_right_eq : splitChild? row18909Orientation.signs box18909_2_gram205_run0 0 0 1 9 (121941821006333) true = box18909_2_gram205_right := by decide +kernel

private def box18909_2_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram205_left.bind (run row18909Orientation.signs 28 0x6052604265914231603140316321432150212130321042966194219464539253615265326391423163903290429661946453549143919031))).map Grid.toRows)
private def box18909_2_gram206_run0 : Option (Grid 12) := box18909_2_gram206_run0Rows.map Grid.ofRows
private theorem box18909_2_gram206_run0_eq : (box18909_2_gram205_left.bind (run row18909Orientation.signs 28 0x6052604265914231603140316321432150212130321042966194219464539253615265326391423163903290429661946453549143919031)) = box18909_2_gram206_run0 := by decide +kernel

private theorem box18909_2_gram206_run : box18909_2_gram205_left.bind (run row18909Orientation.signs 28 0x6052604265914231603140316321432150212130321042966194219464539253615265326391423163903290429661946453549143919031) = box18909_2_gram206_run0 :=
  box18909_2_gram206_run0_eq

def box18909_2_gram206 : Tree 12 := .close 28 0x6052604265914231603140316321432150212130321042966194219464539253615265326391423163903290429661946453549143919031
private theorem box18909_2_gram206_checked : box18909_2_gram206.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram205_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram206_run (by decide +kernel)

private def box18909_2_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram205_right.bind (run row18909Orientation.signs 32 0x5421213032104296219692a56194219491746453615265327491549163914391a971a2714271534163903290724072104296a1957194619491747093645372a1749154914391a971a25190519031))).map Grid.toRows)
private def box18909_2_gram207_run0 : Option (Grid 12) := box18909_2_gram207_run0Rows.map Grid.ofRows
private theorem box18909_2_gram207_run0_eq : (box18909_2_gram205_right.bind (run row18909Orientation.signs 32 0x5421213032104296219692a56194219491746453615265327491549163914391a971a2714271534163903290724072104296a1957194619491747093645372a1749154914391a971a25190519031)) = box18909_2_gram207_run0 := by decide +kernel

private def box18909_2_gram207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram207_run0.bind (run row18909Orientation.signs 7 0x5421213032104296219692a56194))).map Grid.toRows)
private def box18909_2_gram207_run32 : Option (Grid 12) := box18909_2_gram207_run32Rows.map Grid.ofRows
private theorem box18909_2_gram207_run32_eq : (box18909_2_gram207_run0.bind (run row18909Orientation.signs 7 0x5421213032104296219692a56194)) = box18909_2_gram207_run32 := by decide +kernel

private theorem box18909_2_gram207_run : box18909_2_gram205_right.bind (run row18909Orientation.signs 39 0x5421213032104296219692a56194219491746453615265327491549163914391a971a2714271534163903290724072104296a1957194619491747093645372a1749154914391a971a25190519031) = box18909_2_gram207_run32 :=
  run_from_eq row18909Orientation.signs 32 7 0x5421213032104296219692a56194219491746453615265327491549163914391a971a2714271534163903290724072104296a1957194619491747093645372a1749154914391a971a25190519031 box18909_2_gram207_run0_eq (box18909_2_gram207_run32_eq)

def box18909_2_gram207 : Tree 12 := .close 39 0x5421213032104296219692a56194219491746453615265327491549163914391a971a2714271534163903290724072104296a1957194619491747093645372a1749154914391a971a25190519031
private theorem box18909_2_gram207_checked : box18909_2_gram207.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram205_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram207_run (by decide +kernel)

def box18909_2_gram205 : Tree 12 := .split 15 0x4031a19565324391a9716390729063954395a19572937093925354919051 1 9 (121941821006333) box18909_2_gram206 box18909_2_gram207
private theorem box18909_2_gram205_checked : box18909_2_gram205.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram204_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram205_run box18909_2_gram205_left_eq box18909_2_gram205_right_eq box18909_2_gram206_checked box18909_2_gram207_checked

private def box18909_2_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram204_right.bind (run row18909Orientation.signs 32 0xa491a9714271a071a397a195a05270a1a951a195a293a052a971a397a395a195a293a951a397a395a195a093a0737291a971a471a9517251a3974296a1957593709392537591a9519051))).map Grid.toRows)
private def box18909_2_gram208_run0 : Option (Grid 12) := box18909_2_gram208_run0Rows.map Grid.ofRows
private theorem box18909_2_gram208_run0_eq : (box18909_2_gram204_right.bind (run row18909Orientation.signs 32 0xa491a9714271a071a397a195a05270a1a951a195a293a052a971a397a395a195a293a951a397a395a195a093a0737291a971a471a9517251a3974296a1957593709392537591a9519051)) = box18909_2_gram208_run0 := by decide +kernel

private def box18909_2_gram208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram208_run0.bind (run row18909Orientation.signs 5 0xa491a9714271a071a397))).map Grid.toRows)
private def box18909_2_gram208_run32 : Option (Grid 12) := box18909_2_gram208_run32Rows.map Grid.ofRows
private theorem box18909_2_gram208_run32_eq : (box18909_2_gram208_run0.bind (run row18909Orientation.signs 5 0xa491a9714271a071a397)) = box18909_2_gram208_run32 := by decide +kernel

private theorem box18909_2_gram208_run : box18909_2_gram204_right.bind (run row18909Orientation.signs 37 0xa491a9714271a071a397a195a05270a1a951a195a293a052a971a397a395a195a293a951a397a395a195a093a0737291a971a471a9517251a3974296a1957593709392537591a9519051) = box18909_2_gram208_run32 :=
  run_from_eq row18909Orientation.signs 32 5 0xa491a9714271a071a397a195a05270a1a951a195a293a052a971a397a395a195a293a951a397a395a195a093a0737291a971a471a9517251a3974296a1957593709392537591a9519051 box18909_2_gram208_run0_eq (box18909_2_gram208_run32_eq)

private def box18909_2_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram208_run32 0 0 1 9 (121941821006333) false).map Grid.toRows)
private def box18909_2_gram208_left : Option (Grid 12) := box18909_2_gram208_leftRows.map Grid.ofRows
private theorem box18909_2_gram208_left_eq : splitChild? row18909Orientation.signs box18909_2_gram208_run32 0 0 1 9 (121941821006333) false = box18909_2_gram208_left := by decide +kernel

private def box18909_2_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram208_run32 0 0 1 9 (121941821006333) true).map Grid.toRows)
private def box18909_2_gram208_right : Option (Grid 12) := box18909_2_gram208_rightRows.map Grid.ofRows
private theorem box18909_2_gram208_right_eq : splitChild? row18909Orientation.signs box18909_2_gram208_run32 0 0 1 9 (121941821006333) true = box18909_2_gram208_right := by decide +kernel

private def box18909_2_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram208_left.bind (run row18909Orientation.signs 32 0xb096b084b4a38093b0736052b93243a190a1a491a971a341a03150213290a48098402130b3a8a397a19521937093925390a1a391a971a951a03140313290a840a497a397a195a052a4914391a291a971a9519031))).map Grid.toRows)
private def box18909_2_gram209_run0 : Option (Grid 12) := box18909_2_gram209_run0Rows.map Grid.ofRows
private theorem box18909_2_gram209_run0_eq : (box18909_2_gram208_left.bind (run row18909Orientation.signs 32 0xb096b084b4a38093b0736052b93243a190a1a491a971a341a03150213290a48098402130b3a8a397a19521937093925390a1a391a971a951a03140313290a840a497a397a195a052a4914391a291a971a9519031)) = box18909_2_gram209_run0 := by decide +kernel

private def box18909_2_gram209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram209_run0.bind (run row18909Orientation.signs 10 0xb096b084b4a38093b0736052b93243a190a1a491))).map Grid.toRows)
private def box18909_2_gram209_run32 : Option (Grid 12) := box18909_2_gram209_run32Rows.map Grid.ofRows
private theorem box18909_2_gram209_run32_eq : (box18909_2_gram209_run0.bind (run row18909Orientation.signs 10 0xb096b084b4a38093b0736052b93243a190a1a491)) = box18909_2_gram209_run32 := by decide +kernel

private theorem box18909_2_gram209_run : box18909_2_gram208_left.bind (run row18909Orientation.signs 42 0xb096b084b4a38093b0736052b93243a190a1a491a971a341a03150213290a48098402130b3a8a397a19521937093925390a1a391a971a951a03140313290a840a497a397a195a052a4914391a291a971a9519031) = box18909_2_gram209_run32 :=
  run_from_eq row18909Orientation.signs 32 10 0xb096b084b4a38093b0736052b93243a190a1a491a971a341a03150213290a48098402130b3a8a397a19521937093925390a1a391a971a951a03140313290a840a497a397a195a052a4914391a291a971a9519031 box18909_2_gram209_run0_eq (box18909_2_gram209_run32_eq)

def box18909_2_gram209 : Tree 12 := .close 42 0xb096b084b4a38093b0736052b93243a190a1a491a971a341a03150213290a48098402130b3a8a397a19521937093925390a1a391a971a951a03140313290a840a497a397a195a052a4914391a291a971a9519031
private theorem box18909_2_gram209_checked : box18909_2_gram209.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram208_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram209_run (by decide +kernel)

private def box18909_2_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram208_right.bind (run row18909Orientation.signs 32 0x40b8b4968093b073b06260526042b93290a160a1a6916491a9716471b2714271b7619031403176215021984021303210b3a8b1a7a397429672a5a1956194a084917421747293b18364539253a3526152a052653275a172a17591a4917491549163914391a2917291a971a951903140316390a84021303210b3a8a397a395a19581947194619421949174a09364926092a491749143914291a95190519031a840))).map Grid.toRows)
private def box18909_2_gram210_run0 : Option (Grid 12) := box18909_2_gram210_run0Rows.map Grid.ofRows
private theorem box18909_2_gram210_run0_eq : (box18909_2_gram208_right.bind (run row18909Orientation.signs 32 0x40b8b4968093b073b06260526042b93290a160a1a6916491a9716471b2714271b7619031403176215021984021303210b3a8b1a7a397429672a5a1956194a084917421747293b18364539253a3526152a052653275a172a17591a4917491549163914391a2917291a971a951903140316390a84021303210b3a8a397a395a19581947194619421949174a09364926092a491749143914291a95190519031a840)) = box18909_2_gram210_run0 := by decide +kernel

private def box18909_2_gram210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram210_run0.bind (run row18909Orientation.signs 32 0x40b8b4968093b073b06260526042b93290a160a1a6916491a9716471b2714271b7619031403176215021984021303210b3a8b1a7a397429672a5a1956194a084917421747293b18364539253a3526152a052653275a172a17591a49174915491))).map Grid.toRows)
private def box18909_2_gram210_run32 : Option (Grid 12) := box18909_2_gram210_run32Rows.map Grid.ofRows
private theorem box18909_2_gram210_run32_eq : (box18909_2_gram210_run0.bind (run row18909Orientation.signs 32 0x40b8b4968093b073b06260526042b93290a160a1a6916491a9716471b2714271b7619031403176215021984021303210b3a8b1a7a397429672a5a1956194a084917421747293b18364539253a3526152a052653275a172a17591a49174915491)) = box18909_2_gram210_run32 := by decide +kernel

private def box18909_2_gram210_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram210_run32.bind (run row18909Orientation.signs 16 0x40b8b4968093b073b06260526042b93290a160a1a6916491a9716471b2714271))).map Grid.toRows)
private def box18909_2_gram210_run64 : Option (Grid 12) := box18909_2_gram210_run64Rows.map Grid.ofRows
private theorem box18909_2_gram210_run64_eq : (box18909_2_gram210_run32.bind (run row18909Orientation.signs 16 0x40b8b4968093b073b06260526042b93290a160a1a6916491a9716471b2714271)) = box18909_2_gram210_run64 := by decide +kernel

private theorem box18909_2_gram210_run : box18909_2_gram208_right.bind (run row18909Orientation.signs 80 0x40b8b4968093b073b06260526042b93290a160a1a6916491a9716471b2714271b7619031403176215021984021303210b3a8b1a7a397429672a5a1956194a084917421747293b18364539253a3526152a052653275a172a17591a4917491549163914391a2917291a971a951903140316390a84021303210b3a8a397a395a19581947194619421949174a09364926092a491749143914291a95190519031a840) = box18909_2_gram210_run64 :=
  run_from_eq row18909Orientation.signs 32 48 0x40b8b4968093b073b06260526042b93290a160a1a6916491a9716471b2714271b7619031403176215021984021303210b3a8b1a7a397429672a5a1956194a084917421747293b18364539253a3526152a052653275a172a17591a4917491549163914391a2917291a971a951903140316390a84021303210b3a8a397a395a19581947194619421949174a09364926092a491749143914291a95190519031a840 box18909_2_gram210_run0_eq (run_from_eq row18909Orientation.signs 32 16 0x40b8b4968093b073b06260526042b93290a160a1a6916491a9716471b2714271b7619031403176215021984021303210b3a8b1a7a397429672a5a1956194a084917421747293b18364539253a3526152a052653275a172a17591a49174915491 box18909_2_gram210_run32_eq (box18909_2_gram210_run64_eq))

def box18909_2_gram210 : Tree 12 := .close 80 0x40b8b4968093b073b06260526042b93290a160a1a6916491a9716471b2714271b7619031403176215021984021303210b3a8b1a7a397429672a5a1956194a084917421747293b18364539253a3526152a052653275a172a17591a4917491549163914391a2917291a971a951903140316390a84021303210b3a8a397a395a19581947194619421949174a09364926092a491749143914291a95190519031a840
private theorem box18909_2_gram210_checked : box18909_2_gram210.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram208_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram210_run (by decide +kernel)

def box18909_2_gram208 : Tree 12 := .split 37 0xa491a9714271a071a397a195a05270a1a951a195a293a052a971a397a395a195a293a951a397a395a195a093a0737291a971a471a9517251a3974296a1957593709392537591a9519051 1 9 (121941821006333) box18909_2_gram209 box18909_2_gram210
private theorem box18909_2_gram208_checked : box18909_2_gram208.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram204_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram208_run box18909_2_gram208_left_eq box18909_2_gram208_right_eq box18909_2_gram209_checked box18909_2_gram210_checked

def box18909_2_gram204 : Tree 12 := .split 6 0xa195a971a195a971a1956593 5 9 (145302111423694) box18909_2_gram205 box18909_2_gram208
private theorem box18909_2_gram204_checked : box18909_2_gram204.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram203_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram204_run box18909_2_gram204_left_eq box18909_2_gram204_right_eq box18909_2_gram205_checked box18909_2_gram208_checked

private def box18909_2_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram203_right.bind (run row18909Orientation.signs 24 0x429621939253605290515021213032102193925321303210219392532130321021934031213032102193925343919031))).map Grid.toRows)
private def box18909_2_gram211_run0 : Option (Grid 12) := box18909_2_gram211_run0Rows.map Grid.ofRows
private theorem box18909_2_gram211_run0_eq : (box18909_2_gram203_right.bind (run row18909Orientation.signs 24 0x429621939253605290515021213032102193925321303210219392532130321021934031213032102193925343919031)) = box18909_2_gram211_run0 := by decide +kernel

private theorem box18909_2_gram211_run : box18909_2_gram203_right.bind (run row18909Orientation.signs 24 0x429621939253605290515021213032102193925321303210219392532130321021934031213032102193925343919031) = box18909_2_gram211_run0 :=
  box18909_2_gram211_run0_eq

private def box18909_2_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram211_run0 0 0 5 9 (145302111423694) false).map Grid.toRows)
private def box18909_2_gram211_left : Option (Grid 12) := box18909_2_gram211_leftRows.map Grid.ofRows
private theorem box18909_2_gram211_left_eq : splitChild? row18909Orientation.signs box18909_2_gram211_run0 0 0 5 9 (145302111423694) false = box18909_2_gram211_left := by decide +kernel

private def box18909_2_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram211_run0 0 0 5 9 (145302111423694) true).map Grid.toRows)
private def box18909_2_gram211_right : Option (Grid 12) := box18909_2_gram211_rightRows.map Grid.ofRows
private theorem box18909_2_gram211_right_eq : splitChild? row18909Orientation.signs box18909_2_gram211_run0 0 0 5 9 (145302111423694) true = box18909_2_gram211_right := by decide +kernel

private def box18909_2_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram211_left.bind (run row18909Orientation.signs 19 0x9342423143212130321042962194925364924231213032104296219464924296925364924231))).map Grid.toRows)
private def box18909_2_gram212_run0 : Option (Grid 12) := box18909_2_gram212_run0Rows.map Grid.ofRows
private theorem box18909_2_gram212_run0_eq : (box18909_2_gram211_left.bind (run row18909Orientation.signs 19 0x9342423143212130321042962194925364924231213032104296219464924296925364924231)) = box18909_2_gram212_run0 := by decide +kernel

private theorem box18909_2_gram212_run : box18909_2_gram211_left.bind (run row18909Orientation.signs 19 0x9342423143212130321042962194925364924231213032104296219464924296925364924231) = box18909_2_gram212_run0 :=
  box18909_2_gram212_run0_eq

def box18909_2_gram212 : Tree 12 := .close 19 0x9342423143212130321042962194925364924231213032104296219464924296925364924231
private theorem box18909_2_gram212_checked : box18909_2_gram212.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram211_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram212_run (by decide +kernel)

private def box18909_2_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram211_right.bind (run row18909Orientation.signs 32 0x62316321213063103210619460942193925361526052653263916451905150216390213032106194659321939253649260926152605290514231502163902130321042966593219392536052549190515021639021303210))).map Grid.toRows)
private def box18909_2_gram213_run0 : Option (Grid 12) := box18909_2_gram213_run0Rows.map Grid.ofRows
private theorem box18909_2_gram213_run0_eq : (box18909_2_gram211_right.bind (run row18909Orientation.signs 32 0x62316321213063103210619460942193925361526052653263916451905150216390213032106194659321939253649260926152605290514231502163902130321042966593219392536052549190515021639021303210)) = box18909_2_gram213_run0 := by decide +kernel

private def box18909_2_gram213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram213_run0.bind (run row18909Orientation.signs 12 0x623163212130631032106194609421939253615260526532))).map Grid.toRows)
private def box18909_2_gram213_run32 : Option (Grid 12) := box18909_2_gram213_run32Rows.map Grid.ofRows
private theorem box18909_2_gram213_run32_eq : (box18909_2_gram213_run0.bind (run row18909Orientation.signs 12 0x623163212130631032106194609421939253615260526532)) = box18909_2_gram213_run32 := by decide +kernel

private theorem box18909_2_gram213_run : box18909_2_gram211_right.bind (run row18909Orientation.signs 44 0x62316321213063103210619460942193925361526052653263916451905150216390213032106194659321939253649260926152605290514231502163902130321042966593219392536052549190515021639021303210) = box18909_2_gram213_run32 :=
  run_from_eq row18909Orientation.signs 32 12 0x62316321213063103210619460942193925361526052653263916451905150216390213032106194659321939253649260926152605290514231502163902130321042966593219392536052549190515021639021303210 box18909_2_gram213_run0_eq (box18909_2_gram213_run32_eq)

def box18909_2_gram213 : Tree 12 := .close 44 0x62316321213063103210619460942193925361526052653263916451905150216390213032106194659321939253649260926152605290514231502163902130321042966593219392536052549190515021639021303210
private theorem box18909_2_gram213_checked : box18909_2_gram213.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram211_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram213_run (by decide +kernel)

def box18909_2_gram211 : Tree 12 := .split 24 0x429621939253605290515021213032102193925321303210219392532130321021934031213032102193925343919031 5 9 (145302111423694) box18909_2_gram212 box18909_2_gram213
private theorem box18909_2_gram211_checked : box18909_2_gram211.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram203_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram211_run box18909_2_gram211_left_eq box18909_2_gram211_right_eq box18909_2_gram212_checked box18909_2_gram213_checked

def box18909_2_gram203 : Tree 12 := .split 10 0x9174749191747491435191747491549143717194 3 9 (-39396362540815) box18909_2_gram204 box18909_2_gram211
private theorem box18909_2_gram203_checked : box18909_2_gram203.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram199_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram203_run box18909_2_gram203_left_eq box18909_2_gram203_right_eq box18909_2_gram204_checked box18909_2_gram211_checked

def box18909_2_gram199 : Tree 12 := .split 1 0x9051 1 9 (109390982763004) box18909_2_gram200 box18909_2_gram203
private theorem box18909_2_gram199_checked : box18909_2_gram199.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram198_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram199_run box18909_2_gram199_left_eq box18909_2_gram199_right_eq box18909_2_gram200_checked box18909_2_gram203_checked

private def box18909_2_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram198_right.bind (run row18909Orientation.signs 4 0x6152659242969253))).map Grid.toRows)
private def box18909_2_gram214_run0 : Option (Grid 12) := box18909_2_gram214_run0Rows.map Grid.ofRows
private theorem box18909_2_gram214_run0_eq : (box18909_2_gram198_right.bind (run row18909Orientation.signs 4 0x6152659242969253)) = box18909_2_gram214_run0 := by decide +kernel

private theorem box18909_2_gram214_run : box18909_2_gram198_right.bind (run row18909Orientation.signs 4 0x6152659242969253) = box18909_2_gram214_run0 :=
  box18909_2_gram214_run0_eq

private def box18909_2_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram214_run0 0 0 1 9 (109390982763004) false).map Grid.toRows)
private def box18909_2_gram214_left : Option (Grid 12) := box18909_2_gram214_leftRows.map Grid.ofRows
private theorem box18909_2_gram214_left_eq : splitChild? row18909Orientation.signs box18909_2_gram214_run0 0 0 1 9 (109390982763004) false = box18909_2_gram214_left := by decide +kernel

private def box18909_2_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram214_run0 0 0 1 9 (109390982763004) true).map Grid.toRows)
private def box18909_2_gram214_right : Option (Grid 12) := box18909_2_gram214_rightRows.map Grid.ofRows
private theorem box18909_2_gram214_right_eq : splitChild? row18909Orientation.signs box18909_2_gram214_run0 0 0 1 9 (109390982763004) true = box18909_2_gram214_right := by decide +kernel

private def box18909_2_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram214_left.bind (run row18909Orientation.signs 5 0x91529231213032102193))).map Grid.toRows)
private def box18909_2_gram215_run0 : Option (Grid 12) := box18909_2_gram215_run0Rows.map Grid.ofRows
private theorem box18909_2_gram215_run0_eq : (box18909_2_gram214_left.bind (run row18909Orientation.signs 5 0x91529231213032102193)) = box18909_2_gram215_run0 := by decide +kernel

private theorem box18909_2_gram215_run : box18909_2_gram214_left.bind (run row18909Orientation.signs 5 0x91529231213032102193) = box18909_2_gram215_run0 :=
  box18909_2_gram215_run0_eq

def box18909_2_gram215 : Tree 12 := .close 5 0x91529231213032102193
private theorem box18909_2_gram215_checked : box18909_2_gram215.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram214_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram215_run (by decide +kernel)

private def box18909_2_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram214_right.bind (run row18909Orientation.signs 32 0x615265326350213032102153536250625361605163215021213061203210215365925362506260526051632150212130612032106194219463916451605121303210429661949174925361526052749164515021213032106194219464925491429142517194917474915491))).map Grid.toRows)
private def box18909_2_gram216_run0 : Option (Grid 12) := box18909_2_gram216_run0Rows.map Grid.ofRows
private theorem box18909_2_gram216_run0_eq : (box18909_2_gram214_right.bind (run row18909Orientation.signs 32 0x615265326350213032102153536250625361605163215021213061203210215365925362506260526051632150212130612032106194219463916451605121303210429661949174925361526052749164515021213032106194219464925491429142517194917474915491)) = box18909_2_gram216_run0 := by decide +kernel

private def box18909_2_gram216_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram216_run0.bind (run row18909Orientation.signs 22 0x6152653263502130321021535362506253616051632150212130612032102153659253625062605260516321))).map Grid.toRows)
private def box18909_2_gram216_run32 : Option (Grid 12) := box18909_2_gram216_run32Rows.map Grid.ofRows
private theorem box18909_2_gram216_run32_eq : (box18909_2_gram216_run0.bind (run row18909Orientation.signs 22 0x6152653263502130321021535362506253616051632150212130612032102153659253625062605260516321)) = box18909_2_gram216_run32 := by decide +kernel

private theorem box18909_2_gram216_run : box18909_2_gram214_right.bind (run row18909Orientation.signs 54 0x615265326350213032102153536250625361605163215021213061203210215365925362506260526051632150212130612032106194219463916451605121303210429661949174925361526052749164515021213032106194219464925491429142517194917474915491) = box18909_2_gram216_run32 :=
  run_from_eq row18909Orientation.signs 32 22 0x615265326350213032102153536250625361605163215021213061203210215365925362506260526051632150212130612032106194219463916451605121303210429661949174925361526052749164515021213032106194219464925491429142517194917474915491 box18909_2_gram216_run0_eq (box18909_2_gram216_run32_eq)

def box18909_2_gram216 : Tree 12 := .close 54 0x615265326350213032102153536250625361605163215021213061203210215365925362506260526051632150212130612032106194219463916451605121303210429661949174925361526052749164515021213032106194219464925491429142517194917474915491
private theorem box18909_2_gram216_checked : box18909_2_gram216.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram214_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram216_run (by decide +kernel)

def box18909_2_gram214 : Tree 12 := .split 4 0x6152659242969253 1 9 (109390982763004) box18909_2_gram215 box18909_2_gram216
private theorem box18909_2_gram214_checked : box18909_2_gram214.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram198_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram214_run box18909_2_gram214_left_eq box18909_2_gram214_right_eq box18909_2_gram215_checked box18909_2_gram216_checked

def box18909_2_gram198 : Tree 12 := .split 0 0x0 5 9 (163210338395993) box18909_2_gram199 box18909_2_gram214
theorem box18909_2_gram198_checked : box18909_2_gram198.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram182_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram198_run box18909_2_gram198_left_eq box18909_2_gram198_right_eq box18909_2_gram199_checked box18909_2_gram214_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
