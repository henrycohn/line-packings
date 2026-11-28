module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box08.box23860_8_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box08.box23860_8_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box08.box23860_8_gram34

/-! # Gram checks for row 23860 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23860_8_gram1 : Tree 12 := .split 12 0x502121303210215321303210215321303210215321303210 1 11 (64791291125860) box23860_8_gram2 box23860_8_gram5
private theorem box23860_8_gram1_checked : box23860_8_gram1.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box23860_8_gram1_run box23860_8_gram1_left_eq box23860_8_gram1_right_eq box23860_8_gram2_checked box23860_8_gram5_checked

def box23860_8_gram0 : Tree 12 := .split 8 0x21532130712032107385215321303210 1 11 (111677642323810) box23860_8_gram1 box23860_8_gram34
private theorem box23860_8_gram0_checked : box23860_8_gram0.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_start = true :=
  Tree.checkToFrom_split_eq box23860_8_gram0_run box23860_8_gram0_left_eq box23860_8_gram0_right_eq box23860_8_gram1_checked box23860_8_gram34_checked

def box23860_8 : CoherenceTree 12 := .box box23860_8_gram0

theorem box23860_8_checked : box23860_8.withAngles row23860Pattern row23860Orientation.signs row23860Cuts
    (fun _ _ => false) (205265626766245, 205450344719711) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23860Pattern) (s := row23860Orientation.signs) (cuts := row23860Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205450344719711)) (t := box23860_8_gram0)
    box23860_8_start_eq box23860_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
