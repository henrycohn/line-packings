module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27959Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27959Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27959 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27959_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27959Pattern row27959Cuts (206004498580110, 206743370393976)))).map Grid.toRows)
private def box27959_2_start : Option (Grid 12) := box27959_2_startRows.map Grid.ofRows
private theorem box27959_2_start_eq : (some (angleStart row27959Pattern row27959Cuts (206004498580110, 206743370393976))) = box27959_2_start := by decide +kernel

private def box27959_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_2_start.bind (run row27959Orientation.signs 9 0x32107398a04197a8a184a781827185412150))).map Grid.toRows)
private def box27959_2_gram0_run0 : Option (Grid 12) := box27959_2_gram0_run0Rows.map Grid.ofRows
private theorem box27959_2_gram0_run0_eq : (box27959_2_start.bind (run row27959Orientation.signs 9 0x32107398a04197a8a184a781827185412150)) = box27959_2_gram0_run0 := by decide +kernel

private theorem box27959_2_gram0_run : box27959_2_start.bind (run row27959Orientation.signs 9 0x32107398a04197a8a184a781827185412150) = box27959_2_gram0_run0 :=
  box27959_2_gram0_run0_eq

private def box27959_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_2_gram0_run0 0 0 3 7 (90920483690032) false).map Grid.toRows)
private def box27959_2_gram0_left : Option (Grid 12) := box27959_2_gram0_leftRows.map Grid.ofRows
private theorem box27959_2_gram0_left_eq : splitChild? row27959Orientation.signs box27959_2_gram0_run0 0 0 3 7 (90920483690032) false = box27959_2_gram0_left := by decide +kernel

private def box27959_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_2_gram0_run0 0 0 3 7 (90920483690032) true).map Grid.toRows)
private def box27959_2_gram0_right : Option (Grid 12) := box27959_2_gram0_rightRows.map Grid.ofRows
private theorem box27959_2_gram0_right_eq : splitChild? row27959Orientation.signs box27959_2_gram0_run0 0 0 3 7 (90920483690032) true = box27959_2_gram0_right := by decide +kernel

private def box27959_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_2_gram0_left.bind (run row27959Orientation.signs 2 0x43759783))).map Grid.toRows)
private def box27959_2_gram1_run0 : Option (Grid 12) := box27959_2_gram1_run0Rows.map Grid.ofRows
private theorem box27959_2_gram1_run0_eq : (box27959_2_gram0_left.bind (run row27959Orientation.signs 2 0x43759783)) = box27959_2_gram1_run0 := by decide +kernel

private theorem box27959_2_gram1_run : box27959_2_gram0_left.bind (run row27959Orientation.signs 2 0x43759783) = box27959_2_gram1_run0 :=
  box27959_2_gram1_run0_eq

private def box27959_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_2_gram1_run0 0 0 3 7 (55492295888005) false).map Grid.toRows)
private def box27959_2_gram1_left : Option (Grid 12) := box27959_2_gram1_leftRows.map Grid.ofRows
private theorem box27959_2_gram1_left_eq : splitChild? row27959Orientation.signs box27959_2_gram1_run0 0 0 3 7 (55492295888005) false = box27959_2_gram1_left := by decide +kernel

private def box27959_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_2_gram1_run0 0 0 3 7 (55492295888005) true).map Grid.toRows)
private def box27959_2_gram1_right : Option (Grid 12) := box27959_2_gram1_rightRows.map Grid.ofRows
private theorem box27959_2_gram1_right_eq : splitChild? row27959Orientation.signs box27959_2_gram1_run0 0 0 3 7 (55492295888005) true = box27959_2_gram1_right := by decide +kernel

private def box27959_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_2_gram1_left.bind (run row27959Orientation.signs 22 0x90a4a0529471a2b6b27352739173ba53b753a253a053a3529781534150414031327091739143437150717031))).map Grid.toRows)
private def box27959_2_gram2_run0 : Option (Grid 12) := box27959_2_gram2_run0Rows.map Grid.ofRows
private theorem box27959_2_gram2_run0_eq : (box27959_2_gram1_left.bind (run row27959Orientation.signs 22 0x90a4a0529471a2b6b27352739173ba53b753a253a053a3529781534150414031327091739143437150717031)) = box27959_2_gram2_run0 := by decide +kernel

private theorem box27959_2_gram2_run : box27959_2_gram1_left.bind (run row27959Orientation.signs 22 0x90a4a0529471a2b6b27352739173ba53b753a253a053a3529781534150414031327091739143437150717031) = box27959_2_gram2_run0 :=
  box27959_2_gram2_run0_eq

def box27959_2_gram2 : Tree 12 := .close 22 0x90a4a0529471a2b6b27352739173ba53b753a253a053a3529781534150414031327091739143437150717031
private theorem box27959_2_gram2_checked : box27959_2_gram2.checkToFrom row27959Orientation.signs (fun _ => false) box27959_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box27959_2_gram2_run (by decide +kernel)

private def box27959_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_2_gram1_right.bind (run row27959Orientation.signs 32 0x972192a0a2902130921021a8a2b692b6b2a696a582a532a590a4a394a094a17491749083ba53a072a352a7918091a28194718271954194a02190a540a140a2b692b6b2a6a394a094a17491749083ba53a753a352a052a781a281827194a02190a140a2b692b6b2a680a4ba53a352a052a28182712190a2b692b6b2a682a5ba53a072a352a2812190a2b692b6b2a682a596b4ba53a3529471a2b6a184a084928382739173ba53b253a253a352a781857184715341a041504140313270978381738073437150717031))).map Grid.toRows)
private def box27959_2_gram3_run0 : Option (Grid 12) := box27959_2_gram3_run0Rows.map Grid.ofRows
private theorem box27959_2_gram3_run0_eq : (box27959_2_gram1_right.bind (run row27959Orientation.signs 32 0x972192a0a2902130921021a8a2b692b6b2a696a582a532a590a4a394a094a17491749083ba53a072a352a7918091a28194718271954194a02190a540a140a2b692b6b2a6a394a094a17491749083ba53a753a352a052a781a281827194a02190a140a2b692b6b2a680a4ba53a352a052a28182712190a2b692b6b2a682a5ba53a072a352a2812190a2b692b6b2a682a596b4ba53a3529471a2b6a184a084928382739173ba53b253a253a352a781857184715341a041504140313270978381738073437150717031)) = box27959_2_gram3_run0 := by decide +kernel

private def box27959_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_2_gram3_run0.bind (run row27959Orientation.signs 32 0x972192a0a2902130921021a8a2b692b6b2a696a582a532a590a4a394a094a17491749083ba53a072a352a7918091a28194718271954194a02190a540a140a2b692b6b2a6a394a094a17491749083ba53a753a352a052a781a281827194a02190a140a2b692b6b2a680a4ba53a352a052a28182712190a2b692b6b2a682a5ba53a072a352a2812190))).map Grid.toRows)
private def box27959_2_gram3_run32 : Option (Grid 12) := box27959_2_gram3_run32Rows.map Grid.ofRows
private theorem box27959_2_gram3_run32_eq : (box27959_2_gram3_run0.bind (run row27959Orientation.signs 32 0x972192a0a2902130921021a8a2b692b6b2a696a582a532a590a4a394a094a17491749083ba53a072a352a7918091a28194718271954194a02190a540a140a2b692b6b2a6a394a094a17491749083ba53a753a352a052a781a281827194a02190a140a2b692b6b2a680a4ba53a352a052a28182712190a2b692b6b2a682a5ba53a072a352a2812190)) = box27959_2_gram3_run32 := by decide +kernel

private def box27959_2_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_2_gram3_run32.bind (run row27959Orientation.signs 32 0x972192a0a2902130921021a8a2b692b6b2a696a582a532a590a4a394a094a17491749083ba53a072a352a7918091a28194718271954194a02190a540a140a2b692b6b2a6a394a094))).map Grid.toRows)
private def box27959_2_gram3_run64 : Option (Grid 12) := box27959_2_gram3_run64Rows.map Grid.ofRows
private theorem box27959_2_gram3_run64_eq : (box27959_2_gram3_run32.bind (run row27959Orientation.signs 32 0x972192a0a2902130921021a8a2b692b6b2a696a582a532a590a4a394a094a17491749083ba53a072a352a7918091a28194718271954194a02190a540a140a2b692b6b2a6a394a094)) = box27959_2_gram3_run64 := by decide +kernel

private def box27959_2_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_2_gram3_run64.bind (run row27959Orientation.signs 4 0x972192a0a2902130))).map Grid.toRows)
private def box27959_2_gram3_run96 : Option (Grid 12) := box27959_2_gram3_run96Rows.map Grid.ofRows
private theorem box27959_2_gram3_run96_eq : (box27959_2_gram3_run64.bind (run row27959Orientation.signs 4 0x972192a0a2902130)) = box27959_2_gram3_run96 := by decide +kernel

private theorem box27959_2_gram3_run : box27959_2_gram1_right.bind (run row27959Orientation.signs 100 0x972192a0a2902130921021a8a2b692b6b2a696a582a532a590a4a394a094a17491749083ba53a072a352a7918091a28194718271954194a02190a540a140a2b692b6b2a6a394a094a17491749083ba53a753a352a052a781a281827194a02190a140a2b692b6b2a680a4ba53a352a052a28182712190a2b692b6b2a682a5ba53a072a352a2812190a2b692b6b2a682a596b4ba53a3529471a2b6a184a084928382739173ba53b253a253a352a781857184715341a041504140313270978381738073437150717031) = box27959_2_gram3_run96 :=
  run_from_eq row27959Orientation.signs 32 68 0x972192a0a2902130921021a8a2b692b6b2a696a582a532a590a4a394a094a17491749083ba53a072a352a7918091a28194718271954194a02190a540a140a2b692b6b2a6a394a094a17491749083ba53a753a352a052a781a281827194a02190a140a2b692b6b2a680a4ba53a352a052a28182712190a2b692b6b2a682a5ba53a072a352a2812190a2b692b6b2a682a596b4ba53a3529471a2b6a184a084928382739173ba53b253a253a352a781857184715341a041504140313270978381738073437150717031 box27959_2_gram3_run0_eq (run_from_eq row27959Orientation.signs 32 36 0x972192a0a2902130921021a8a2b692b6b2a696a582a532a590a4a394a094a17491749083ba53a072a352a7918091a28194718271954194a02190a540a140a2b692b6b2a6a394a094a17491749083ba53a753a352a052a781a281827194a02190a140a2b692b6b2a680a4ba53a352a052a28182712190a2b692b6b2a682a5ba53a072a352a2812190 box27959_2_gram3_run32_eq (run_from_eq row27959Orientation.signs 32 4 0x972192a0a2902130921021a8a2b692b6b2a696a582a532a590a4a394a094a17491749083ba53a072a352a7918091a28194718271954194a02190a540a140a2b692b6b2a6a394a094 box27959_2_gram3_run64_eq (box27959_2_gram3_run96_eq)))

def box27959_2_gram3 : Tree 12 := .close 100 0x972192a0a2902130921021a8a2b692b6b2a696a582a532a590a4a394a094a17491749083ba53a072a352a7918091a28194718271954194a02190a540a140a2b692b6b2a6a394a094a17491749083ba53a753a352a052a781a281827194a02190a140a2b692b6b2a680a4ba53a352a052a28182712190a2b692b6b2a682a5ba53a072a352a2812190a2b692b6b2a682a596b4ba53a3529471a2b6a184a084928382739173ba53b253a253a352a781857184715341a041504140313270978381738073437150717031
private theorem box27959_2_gram3_checked : box27959_2_gram3.checkToFrom row27959Orientation.signs (fun _ => false) box27959_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box27959_2_gram3_run (by decide +kernel)

def box27959_2_gram1 : Tree 12 := .split 2 0x43759783 3 7 (55492295888005) box27959_2_gram2 box27959_2_gram3
private theorem box27959_2_gram1_checked : box27959_2_gram1.checkToFrom row27959Orientation.signs (fun _ => false) box27959_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27959_2_gram1_run box27959_2_gram1_left_eq box27959_2_gram1_right_eq box27959_2_gram2_checked box27959_2_gram3_checked

private def box27959_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_2_gram0_right.bind (run row27959Orientation.signs 32 0x321021a83297a2b692b6b2a696b4a184978394838173ba53b253a352a28184715371437192718271a3412130321073984375a18497839173817353712130739891759783928343713271))).map Grid.toRows)
private def box27959_2_gram4_run0 : Option (Grid 12) := box27959_2_gram4_run0Rows.map Grid.ofRows
private theorem box27959_2_gram4_run0_eq : (box27959_2_gram0_right.bind (run row27959Orientation.signs 32 0x321021a83297a2b692b6b2a696b4a184978394838173ba53b253a352a28184715371437192718271a3412130321073984375a18497839173817353712130739891759783928343713271)) = box27959_2_gram4_run0 := by decide +kernel

private def box27959_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_2_gram4_run0.bind (run row27959Orientation.signs 5 0x321021a83297a2b692b6))).map Grid.toRows)
private def box27959_2_gram4_run32 : Option (Grid 12) := box27959_2_gram4_run32Rows.map Grid.ofRows
private theorem box27959_2_gram4_run32_eq : (box27959_2_gram4_run0.bind (run row27959Orientation.signs 5 0x321021a83297a2b692b6)) = box27959_2_gram4_run32 := by decide +kernel

private theorem box27959_2_gram4_run : box27959_2_gram0_right.bind (run row27959Orientation.signs 37 0x321021a83297a2b692b6b2a696b4a184978394838173ba53b253a352a28184715371437192718271a3412130321073984375a18497839173817353712130739891759783928343713271) = box27959_2_gram4_run32 :=
  run_from_eq row27959Orientation.signs 32 5 0x321021a83297a2b692b6b2a696b4a184978394838173ba53b253a352a28184715371437192718271a3412130321073984375a18497839173817353712130739891759783928343713271 box27959_2_gram4_run0_eq (box27959_2_gram4_run32_eq)

def box27959_2_gram4 : Tree 12 := .close 37 0x321021a83297a2b692b6b2a696b4a184978394838173ba53b253a352a28184715371437192718271a3412130321073984375a18497839173817353712130739891759783928343713271
private theorem box27959_2_gram4_checked : box27959_2_gram4.checkToFrom row27959Orientation.signs (fun _ => false) box27959_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box27959_2_gram4_run (by decide +kernel)

def box27959_2_gram0 : Tree 12 := .split 9 0x32107398a04197a8a184a781827185412150 3 7 (90920483690032) box27959_2_gram1 box27959_2_gram4
private theorem box27959_2_gram0_checked : box27959_2_gram0.checkToFrom row27959Orientation.signs (fun _ => false) box27959_2_start = true :=
  Tree.checkToFrom_split_eq box27959_2_gram0_run box27959_2_gram0_left_eq box27959_2_gram0_right_eq box27959_2_gram1_checked box27959_2_gram4_checked

def box27959_2 : CoherenceTree 12 := .box box27959_2_gram0

theorem box27959_2_checked : box27959_2.withAngles row27959Pattern row27959Orientation.signs row27959Cuts
    (fun _ _ => false) (206004498580110, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27959Pattern) (s := row27959Orientation.signs) (cuts := row27959Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206743370393976)) (t := box27959_2_gram0)
    box27959_2_start_eq box27959_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
