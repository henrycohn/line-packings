module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box10.box12077_10_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box10.box12077_10_gram20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box10.box12077_10_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box10.box12077_10_gram72

/-! # Gram checks for row 12077 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12077_10_gram19 : Tree 12 := .split 0 0x0 10 11 (-161990188302143) box12077_10_gram20 box12077_10_gram57
private theorem box12077_10_gram19_checked : box12077_10_gram19.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box12077_10_gram19_run box12077_10_gram19_left_eq box12077_10_gram19_right_eq box12077_10_gram20_checked box12077_10_gram57_checked

def box12077_10_gram1 : Tree 12 := .split 1 0xa3b7 8 10 (-114965182942013) box12077_10_gram2 box12077_10_gram19
private theorem box12077_10_gram1_checked : box12077_10_gram1.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box12077_10_gram1_run box12077_10_gram1_left_eq box12077_10_gram1_right_eq box12077_10_gram2_checked box12077_10_gram19_checked

def box12077_10_gram0 : Tree 12 := .split 14 0x2130613060323260603293b853b8b5984296a89582957263b0636592 10 11 (-116128698489512) box12077_10_gram1 box12077_10_gram72
private theorem box12077_10_gram0_checked : box12077_10_gram0.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_start = true :=
  Tree.checkToFrom_split_eq box12077_10_gram0_run box12077_10_gram0_left_eq box12077_10_gram0_right_eq box12077_10_gram1_checked box12077_10_gram72_checked

def box12077_10 : CoherenceTree 12 := .box box12077_10_gram0

theorem box12077_10_checked : box12077_10.withAngles row12077Pattern row12077Orientation.signs row12077Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12077Pattern) (s := row12077Orientation.signs) (cuts := row12077Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box12077_10_gram0)
    box12077_10_start_eq box12077_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
