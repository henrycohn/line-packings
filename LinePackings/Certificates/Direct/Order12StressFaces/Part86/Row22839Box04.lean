module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box04.box22839_4_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box04.box22839_4_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box04.box22839_4_gram56

/-! # Gram checks for row 22839 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22839_4_gram28 : Tree 12 := .split 15 0x502121303210215321303210215321303210215321303210215321303210 4 5 (159850790940001) box22839_4_gram29 box22839_4_gram56
private theorem box22839_4_gram28_checked : box22839_4_gram28.checkToFrom row22839Orientation.signs (fun _ => false) box22839_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box22839_4_gram28_run box22839_4_gram28_left_eq box22839_4_gram28_right_eq box22839_4_gram29_checked box22839_4_gram56_checked

def box22839_4_gram0 : Tree 12 := .split 12 0x98a321303210b8a9a398a093215385715371735185316490 4 5 (114066519206825) box22839_4_gram1 box22839_4_gram28
private theorem box22839_4_gram0_checked : box22839_4_gram0.checkToFrom row22839Orientation.signs (fun _ => false) box22839_4_start = true :=
  Tree.checkToFrom_split_eq box22839_4_gram0_run box22839_4_gram0_left_eq box22839_4_gram0_right_eq box22839_4_gram1_checked box22839_4_gram28_checked

def box22839_4 : CoherenceTree 12 := .box box22839_4_gram0

theorem box22839_4_checked : box22839_4.withAngles row22839Pattern row22839Orientation.signs row22839Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22839Pattern) (s := row22839Orientation.signs) (cuts := row22839Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box22839_4_gram0)
    box22839_4_start_eq box22839_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
