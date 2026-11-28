module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30658Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30658Box05.box30658_5_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30658Box05.box30658_5_gram6

/-! # Gram checks for row 30658 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30658_5_gram0 : Tree 12 := .split 144 0xa3b832b7a28753867385a1856185b17581758265b07371b270b2b3a263a260a2a06121b032a0a3b8b2a652a621a653867385b07370b2b3a263a260a2b061a06132a0a3b832b7a2875287b2a6538673858265b07370b2b3a263a260a2a06132a0a3b832b753867385b07370b2b3a263a260a2a06132a052a653867385b07370b2b3a263a260a2a06132a073b832b7a2875287b2a653868265b07370b2b3a263a260a2a06132a0a2875287b2a652a68265b073a07370b2b3a260a2a061806132a032b7a2875287b2a652a664858265b073b0a260a270827062a061a2875287826560a2a061a2875287738582656052527676856385a1856185a475b175a1758175a07576ba75ba52ba53b853a8b986a9867586b486b386538686b581b586a5a965 0 4 (91683901732282) box30658_5_gram1 box30658_5_gram6
private theorem box30658_5_gram0_checked : box30658_5_gram0.checkToFrom row30658Orientation.signs (fun _ => false) box30658_5_start = true :=
  Tree.checkToFrom_split_eq box30658_5_gram0_run box30658_5_gram0_left_eq box30658_5_gram0_right_eq box30658_5_gram1_checked box30658_5_gram6_checked

def box30658_5 : CoherenceTree 12 := .box box30658_5_gram0

theorem box30658_5_checked : box30658_5.withAngles row30658Pattern row30658Orientation.signs row30658Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30658Pattern) (s := row30658Orientation.signs) (cuts := row30658Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box30658_5_gram0)
    box30658_5_start_eq box30658_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
