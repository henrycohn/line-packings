module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box10.box22839_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box10.box22839_10_gram43
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box10.box22839_10_gram80

/-! # Gram checks for row 22839 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22839_10_gram42 : Tree 12 := .split 26 0x54874390843040515487753284302130321021534051213032105487215375328430213032102153439021303210215321303210 4 5 (160520629495033) box22839_10_gram43 box22839_10_gram80
private theorem box22839_10_gram42_checked : box22839_10_gram42.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box22839_10_gram42_run box22839_10_gram42_left_eq box22839_10_gram42_right_eq box22839_10_gram43_checked box22839_10_gram80_checked

def box22839_10_gram0 : Tree 12 := .split 14 0x80515031502121303210b3a921538571537173518531649021303210 4 5 (117061413710058) box22839_10_gram1 box22839_10_gram42
private theorem box22839_10_gram0_checked : box22839_10_gram0.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_start = true :=
  Tree.checkToFrom_split_eq box22839_10_gram0_run box22839_10_gram0_left_eq box22839_10_gram0_right_eq box22839_10_gram1_checked box22839_10_gram42_checked

def box22839_10 : CoherenceTree 12 := .box box22839_10_gram0

theorem box22839_10_checked : box22839_10.withAngles row22839Pattern row22839Orientation.signs row22839Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22839Pattern) (s := row22839Orientation.signs) (cuts := row22839Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box22839_10_gram0)
    box22839_10_start_eq box22839_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
