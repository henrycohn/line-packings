module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21111Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21111Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21111 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21111_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21111Pattern row21111Cuts (206004498580110, 206743370393976)))).map Grid.toRows)
private def box21111_2_start : Option (Grid 12) := box21111_2_startRows.map Grid.ofRows
private theorem box21111_2_start_eq : (some (angleStart row21111Pattern row21111Cuts (206004498580110, 206743370393976))) = box21111_2_start := by decide +kernel

private def box21111_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21111_2_start.bind (run row21111Orientation.signs 5 0x54b77385634061406310))).map Grid.toRows)
private def box21111_2_gram0_run0 : Option (Grid 12) := box21111_2_gram0_run0Rows.map Grid.ofRows
private theorem box21111_2_gram0_run0_eq : (box21111_2_start.bind (run row21111Orientation.signs 5 0x54b77385634061406310)) = box21111_2_gram0_run0 := by decide +kernel

private theorem box21111_2_gram0_run : box21111_2_start.bind (run row21111Orientation.signs 5 0x54b77385634061406310) = box21111_2_gram0_run0 :=
  box21111_2_gram0_run0_eq

private def box21111_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21111Orientation.signs box21111_2_gram0_run0 0 0 1 2 (81986642134916) false).map Grid.toRows)
private def box21111_2_gram0_left : Option (Grid 12) := box21111_2_gram0_leftRows.map Grid.ofRows
private theorem box21111_2_gram0_left_eq : splitChild? row21111Orientation.signs box21111_2_gram0_run0 0 0 1 2 (81986642134916) false = box21111_2_gram0_left := by decide +kernel

private def box21111_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21111Orientation.signs box21111_2_gram0_run0 0 0 1 2 (81986642134916) true).map Grid.toRows)
private def box21111_2_gram0_right : Option (Grid 12) := box21111_2_gram0_rightRows.map Grid.ofRows
private theorem box21111_2_gram0_right_eq : splitChild? row21111Orientation.signs box21111_2_gram0_run0 0 0 1 2 (81986642134916) true = box21111_2_gram0_right := by decide +kernel

private def box21111_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21111_2_gram0_left.bind (run row21111Orientation.signs 32 0xb472b462746276b1b261b2514231614021407120321074a942b6a7b5a4b521b5b4a5b1a5ba54b462b1526052a432a1327032b261b2514231652154103210a2b521b5b4a5b1a542536543b152a432a132b261b2514231ba21532150215410321021b5b1a5ba85a132b261b251325185215021))).map Grid.toRows)
private def box21111_2_gram1_run0 : Option (Grid 12) := box21111_2_gram1_run0Rows.map Grid.ofRows
private theorem box21111_2_gram1_run0_eq : (box21111_2_gram0_left.bind (run row21111Orientation.signs 32 0xb472b462746276b1b261b2514231614021407120321074a942b6a7b5a4b521b5b4a5b1a5ba54b462b1526052a432a1327032b261b2514231652154103210a2b521b5b4a5b1a542536543b152a432a132b261b2514231ba21532150215410321021b5b1a5ba85a132b261b251325185215021)) = box21111_2_gram1_run0 := by decide +kernel

private def box21111_2_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21111_2_gram1_run0.bind (run row21111Orientation.signs 25 0xb472b462746276b1b261b2514231614021407120321074a942b6a7b5a4b521b5b4a5b1a5ba54b462b1526052a432a1327032))).map Grid.toRows)
private def box21111_2_gram1_run32 : Option (Grid 12) := box21111_2_gram1_run32Rows.map Grid.ofRows
private theorem box21111_2_gram1_run32_eq : (box21111_2_gram1_run0.bind (run row21111Orientation.signs 25 0xb472b462746276b1b261b2514231614021407120321074a942b6a7b5a4b521b5b4a5b1a5ba54b462b1526052a432a1327032)) = box21111_2_gram1_run32 := by decide +kernel

private theorem box21111_2_gram1_run : box21111_2_gram0_left.bind (run row21111Orientation.signs 57 0xb472b462746276b1b261b2514231614021407120321074a942b6a7b5a4b521b5b4a5b1a5ba54b462b1526052a432a1327032b261b2514231652154103210a2b521b5b4a5b1a542536543b152a432a132b261b2514231ba21532150215410321021b5b1a5ba85a132b261b251325185215021) = box21111_2_gram1_run32 :=
  run_from_eq row21111Orientation.signs 32 25 0xb472b462746276b1b261b2514231614021407120321074a942b6a7b5a4b521b5b4a5b1a5ba54b462b1526052a432a1327032b261b2514231652154103210a2b521b5b4a5b1a542536543b152a432a132b261b2514231ba21532150215410321021b5b1a5ba85a132b261b251325185215021 box21111_2_gram1_run0_eq (box21111_2_gram1_run32_eq)

def box21111_2_gram1 : Tree 12 := .close 57 0xb472b462746276b1b261b2514231614021407120321074a942b6a7b5a4b521b5b4a5b1a5ba54b462b1526052a432a1327032b261b2514231652154103210a2b521b5b4a5b1a542536543b152a432a132b261b2514231ba21532150215410321021b5b1a5ba85a132b261b251325185215021
private theorem box21111_2_gram1_checked : box21111_2_gram1.checkToFrom row21111Orientation.signs (fun _ => false) box21111_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box21111_2_gram1_run (by decide +kernel)

private def box21111_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21111_2_gram0_right.bind (run row21111Orientation.signs 32 0xa3b8a132b321a3b8b1a5b352a1327032b261b251b32121303210a3b8b1a5a132b261b251b32121303210a3b8b1a5b352a132b261b251b32121303210b1a5b261b251ba216540213054103210a132b26150212130321021303210))).map Grid.toRows)
private def box21111_2_gram2_run0 : Option (Grid 12) := box21111_2_gram2_run0Rows.map Grid.ofRows
private theorem box21111_2_gram2_run0_eq : (box21111_2_gram0_right.bind (run row21111Orientation.signs 32 0xa3b8a132b321a3b8b1a5b352a1327032b261b251b32121303210a3b8b1a5a132b261b251b32121303210a3b8b1a5b352a132b261b251b32121303210b1a5b261b251ba216540213054103210a132b26150212130321021303210)) = box21111_2_gram2_run0 := by decide +kernel

private def box21111_2_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21111_2_gram2_run0.bind (run row21111Orientation.signs 13 0xa3b8a132b321a3b8b1a5b352a1327032b261b251b32121303210))).map Grid.toRows)
private def box21111_2_gram2_run32 : Option (Grid 12) := box21111_2_gram2_run32Rows.map Grid.ofRows
private theorem box21111_2_gram2_run32_eq : (box21111_2_gram2_run0.bind (run row21111Orientation.signs 13 0xa3b8a132b321a3b8b1a5b352a1327032b261b251b32121303210)) = box21111_2_gram2_run32 := by decide +kernel

private theorem box21111_2_gram2_run : box21111_2_gram0_right.bind (run row21111Orientation.signs 45 0xa3b8a132b321a3b8b1a5b352a1327032b261b251b32121303210a3b8b1a5a132b261b251b32121303210a3b8b1a5b352a132b261b251b32121303210b1a5b261b251ba216540213054103210a132b26150212130321021303210) = box21111_2_gram2_run32 :=
  run_from_eq row21111Orientation.signs 32 13 0xa3b8a132b321a3b8b1a5b352a1327032b261b251b32121303210a3b8b1a5a132b261b251b32121303210a3b8b1a5b352a132b261b251b32121303210b1a5b261b251ba216540213054103210a132b26150212130321021303210 box21111_2_gram2_run0_eq (box21111_2_gram2_run32_eq)

private def box21111_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21111Orientation.signs box21111_2_gram2_run32 0 0 1 2 (92880521025062) false).map Grid.toRows)
private def box21111_2_gram2_left : Option (Grid 12) := box21111_2_gram2_leftRows.map Grid.ofRows
private theorem box21111_2_gram2_left_eq : splitChild? row21111Orientation.signs box21111_2_gram2_run32 0 0 1 2 (92880521025062) false = box21111_2_gram2_left := by decide +kernel

private def box21111_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21111Orientation.signs box21111_2_gram2_run32 0 0 1 2 (92880521025062) true).map Grid.toRows)
private def box21111_2_gram2_right : Option (Grid 12) := box21111_2_gram2_rightRows.map Grid.ofRows
private theorem box21111_2_gram2_right_eq : splitChild? row21111Orientation.signs box21111_2_gram2_run32 0 0 1 2 (92880521025062) true = box21111_2_gram2_right := by decide +kernel

private def box21111_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21111_2_gram2_left.bind (run row21111Orientation.signs 32 0x92b6b29696b5b9a5b97496749574927495a392a365b2b7627562b4627462b942764276b1b261b25165216140541074a9a3b8a4b5a2b5b9a5b4a5b1a595a392a374536543b3a2b462b352635260526542a732a432a1327132b261b25154314231ba216521732153215021712042103210))).map Grid.toRows)
private def box21111_2_gram3_run0 : Option (Grid 12) := box21111_2_gram3_run0Rows.map Grid.ofRows
private theorem box21111_2_gram3_run0_eq : (box21111_2_gram2_left.bind (run row21111Orientation.signs 32 0x92b6b29696b5b9a5b97496749574927495a392a365b2b7627562b4627462b942764276b1b261b25165216140541074a9a3b8a4b5a2b5b9a5b4a5b1a595a392a374536543b3a2b462b352635260526542a732a432a1327132b261b25154314231ba216521732153215021712042103210)) = box21111_2_gram3_run0 := by decide +kernel

private def box21111_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21111_2_gram3_run0.bind (run row21111Orientation.signs 24 0x92b6b29696b5b9a5b97496749574927495a392a365b2b7627562b4627462b942764276b1b261b25165216140541074a9))).map Grid.toRows)
private def box21111_2_gram3_run32 : Option (Grid 12) := box21111_2_gram3_run32Rows.map Grid.ofRows
private theorem box21111_2_gram3_run32_eq : (box21111_2_gram3_run0.bind (run row21111Orientation.signs 24 0x92b6b29696b5b9a5b97496749574927495a392a365b2b7627562b4627462b942764276b1b261b25165216140541074a9)) = box21111_2_gram3_run32 := by decide +kernel

private theorem box21111_2_gram3_run : box21111_2_gram2_left.bind (run row21111Orientation.signs 56 0x92b6b29696b5b9a5b97496749574927495a392a365b2b7627562b4627462b942764276b1b261b25165216140541074a9a3b8a4b5a2b5b9a5b4a5b1a595a392a374536543b3a2b462b352635260526542a732a432a1327132b261b25154314231ba216521732153215021712042103210) = box21111_2_gram3_run32 :=
  run_from_eq row21111Orientation.signs 32 24 0x92b6b29696b5b9a5b97496749574927495a392a365b2b7627562b4627462b942764276b1b261b25165216140541074a9a3b8a4b5a2b5b9a5b4a5b1a595a392a374536543b3a2b462b352635260526542a732a432a1327132b261b25154314231ba216521732153215021712042103210 box21111_2_gram3_run0_eq (box21111_2_gram3_run32_eq)

def box21111_2_gram3 : Tree 12 := .close 56 0x92b6b29696b5b9a5b97496749574927495a392a365b2b7627562b4627462b942764276b1b261b25165216140541074a9a3b8a4b5a2b5b9a5b4a5b1a595a392a374536543b3a2b462b352635260526542a732a432a1327132b261b25154314231ba216521732153215021712042103210
private theorem box21111_2_gram3_checked : box21111_2_gram3.checkToFrom row21111Orientation.signs (fun _ => false) box21111_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box21111_2_gram3_run (by decide +kernel)

private def box21111_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21111_2_gram2_right.bind (run row21111Orientation.signs 30 0x7495759495a37462753276b153216140541042103210a3b8b1a5935495a3b352605274325432a13271326521b3217321532150212130712042103210))).map Grid.toRows)
private def box21111_2_gram4_run0 : Option (Grid 12) := box21111_2_gram4_run0Rows.map Grid.ofRows
private theorem box21111_2_gram4_run0_eq : (box21111_2_gram2_right.bind (run row21111Orientation.signs 30 0x7495759495a37462753276b153216140541042103210a3b8b1a5935495a3b352605274325432a13271326521b3217321532150212130712042103210)) = box21111_2_gram4_run0 := by decide +kernel

private theorem box21111_2_gram4_run : box21111_2_gram2_right.bind (run row21111Orientation.signs 30 0x7495759495a37462753276b153216140541042103210a3b8b1a5935495a3b352605274325432a13271326521b3217321532150212130712042103210) = box21111_2_gram4_run0 :=
  box21111_2_gram4_run0_eq

def box21111_2_gram4 : Tree 12 := .close 30 0x7495759495a37462753276b153216140541042103210a3b8b1a5935495a3b352605274325432a13271326521b3217321532150212130712042103210
private theorem box21111_2_gram4_checked : box21111_2_gram4.checkToFrom row21111Orientation.signs (fun _ => false) box21111_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box21111_2_gram4_run (by decide +kernel)

def box21111_2_gram2 : Tree 12 := .split 45 0xa3b8a132b321a3b8b1a5b352a1327032b261b251b32121303210a3b8b1a5a132b261b251b32121303210a3b8b1a5b352a132b261b251b32121303210b1a5b261b251ba216540213054103210a132b26150212130321021303210 1 2 (92880521025062) box21111_2_gram3 box21111_2_gram4
private theorem box21111_2_gram2_checked : box21111_2_gram2.checkToFrom row21111Orientation.signs (fun _ => false) box21111_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box21111_2_gram2_run box21111_2_gram2_left_eq box21111_2_gram2_right_eq box21111_2_gram3_checked box21111_2_gram4_checked

def box21111_2_gram0 : Tree 12 := .split 5 0x54b77385634061406310 1 2 (81986642134916) box21111_2_gram1 box21111_2_gram2
private theorem box21111_2_gram0_checked : box21111_2_gram0.checkToFrom row21111Orientation.signs (fun _ => false) box21111_2_start = true :=
  Tree.checkToFrom_split_eq box21111_2_gram0_run box21111_2_gram0_left_eq box21111_2_gram0_right_eq box21111_2_gram1_checked box21111_2_gram2_checked

def box21111_2 : CoherenceTree 12 := .box box21111_2_gram0

theorem box21111_2_checked : box21111_2.withAngles row21111Pattern row21111Orientation.signs row21111Cuts
    (fun _ _ => false) (206004498580110, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21111Pattern) (s := row21111Orientation.signs) (cuts := row21111Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206743370393976)) (t := box21111_2_gram0)
    box21111_2_start_eq box21111_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
