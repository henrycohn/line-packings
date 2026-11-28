module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box11.box12077_11_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box11.box12077_11_gram20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box11.box12077_11_gram59
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box11.box12077_11_gram76

/-! # Gram checks for row 12077 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12077_11_gram19 : Tree 12 := .split 0 0x0 10 11 (-162539828117555) box12077_11_gram20 box12077_11_gram59
private theorem box12077_11_gram19_checked : box12077_11_gram19.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box12077_11_gram19_run box12077_11_gram19_left_eq box12077_11_gram19_right_eq box12077_11_gram20_checked box12077_11_gram59_checked

def box12077_11_gram1 : Tree 12 := .split 1 0xa3b7 8 10 (-115052523533645) box12077_11_gram2 box12077_11_gram19
private theorem box12077_11_gram1_checked : box12077_11_gram1.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box12077_11_gram1_run box12077_11_gram1_left_eq box12077_11_gram1_right_eq box12077_11_gram2_checked box12077_11_gram19_checked

def box12077_11_gram0 : Tree 12 := .split 16 0x213060323260613060324031326093b853b8b5984296a8958295b08372636592 10 11 (-116858542213403) box12077_11_gram1 box12077_11_gram76
private theorem box12077_11_gram0_checked : box12077_11_gram0.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_start = true :=
  Tree.checkToFrom_split_eq box12077_11_gram0_run box12077_11_gram0_left_eq box12077_11_gram0_right_eq box12077_11_gram1_checked box12077_11_gram76_checked

def box12077_11 : CoherenceTree 12 := .box box12077_11_gram0

theorem box12077_11_checked : box12077_11.withAngles row12077Pattern row12077Orientation.signs row12077Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12077Pattern) (s := row12077Orientation.signs) (cuts := row12077Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box12077_11_gram0)
    box12077_11_start_eq box12077_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
