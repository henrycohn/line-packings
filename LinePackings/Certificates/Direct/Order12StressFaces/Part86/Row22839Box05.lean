module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box05.box22839_5_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box05.box22839_5_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box05.box22839_5_gram58

/-! # Gram checks for row 22839 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22839_5_gram28 : Tree 12 := .split 13 0x5021213032102153213032102153213032102153213032102153 4 5 (160380393783412) box22839_5_gram29 box22839_5_gram58
private theorem box22839_5_gram28_checked : box22839_5_gram28.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box22839_5_gram28_run box22839_5_gram28_left_eq box22839_5_gram28_right_eq box22839_5_gram29_checked box22839_5_gram58_checked

def box22839_5_gram0 : Tree 12 := .split 8 0x98a3a398b8a9a0938571735185316490 4 5 (114756288986714) box22839_5_gram1 box22839_5_gram28
private theorem box22839_5_gram0_checked : box22839_5_gram0.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_start = true :=
  Tree.checkToFrom_split_eq box22839_5_gram0_run box22839_5_gram0_left_eq box22839_5_gram0_right_eq box22839_5_gram1_checked box22839_5_gram28_checked

def box22839_5 : CoherenceTree 12 := .box box22839_5_gram0

theorem box22839_5_checked : box22839_5.withAngles row22839Pattern row22839Orientation.signs row22839Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22839Pattern) (s := row22839Orientation.signs) (cuts := row22839Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box22839_5_gram0)
    box22839_5_start_eq box22839_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
