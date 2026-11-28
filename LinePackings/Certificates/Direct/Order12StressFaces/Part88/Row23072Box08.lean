module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box08.box23072_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box08.box23072_8_gram30

/-! # Gram checks for row 23072 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23072_8_gram0 : Tree 12 := .split 8 0x215376a232107385a0642153a0626490 1 11 (114671920349500) box23072_8_gram1 box23072_8_gram30
private theorem box23072_8_gram0_checked : box23072_8_gram0.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_start = true :=
  Tree.checkToFrom_split_eq box23072_8_gram0_run box23072_8_gram0_left_eq box23072_8_gram0_right_eq box23072_8_gram1_checked box23072_8_gram30_checked

def box23072_8 : CoherenceTree 12 := .box box23072_8_gram0

theorem box23072_8_checked : box23072_8.withAngles row23072Pattern row23072Orientation.signs row23072Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23072Pattern) (s := row23072Orientation.signs) (cuts := row23072Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box23072_8_gram0)
    box23072_8_start_eq box23072_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
