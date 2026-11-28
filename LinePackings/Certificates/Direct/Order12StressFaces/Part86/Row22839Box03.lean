module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box03.box22839_3_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box03.box22839_3_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box03.box22839_3_gram44

/-! # Gram checks for row 22839 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22839_3_gram20 : Tree 12 := .split 15 0x502121303210215321303210215321303210215321303210215321303210 4 5 (159321850168625) box22839_3_gram21 box22839_3_gram44
private theorem box22839_3_gram20_checked : box22839_3_gram20.checkToFrom row22839Orientation.signs (fun _ => false) box22839_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box22839_3_gram20_run box22839_3_gram20_left_eq box22839_3_gram20_right_eq box22839_3_gram21_checked box22839_3_gram44_checked

def box22839_3_gram0 : Tree 12 := .split 28 0x215321303210215321303210215321303210215332102130321098a321303210b8a9a398b9a6a09321538571325185316490439021303210 4 5 (113378073571005) box22839_3_gram1 box22839_3_gram20
private theorem box22839_3_gram0_checked : box22839_3_gram0.checkToFrom row22839Orientation.signs (fun _ => false) box22839_3_start = true :=
  Tree.checkToFrom_split_eq box22839_3_gram0_run box22839_3_gram0_left_eq box22839_3_gram0_right_eq box22839_3_gram1_checked box22839_3_gram20_checked

def box22839_3 : CoherenceTree 12 := .box box22839_3_gram0

theorem box22839_3_checked : box22839_3.withAngles row22839Pattern row22839Orientation.signs row22839Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22839Pattern) (s := row22839Orientation.signs) (cuts := row22839Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box22839_3_gram0)
    box22839_3_start_eq box22839_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
