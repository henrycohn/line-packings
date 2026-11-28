module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part16.Row29668Data

/-! # Gram checks for row 29668 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


private def box29668_1_start : Option (Grid 11) :=
  some (angleStart row29668Pattern row29668Cuts (195937194194333, 196796924326324))

def box29668_1_gram0 : Tree 11 := .split 20 0x213032102153914370322130321021532130321021303210a4966194976471532153735194603210 0 7 (108740388005354) (.close 21 0x907497839861735173908670713086939873916386536172706263526570974076407130762073203210) (.split 1 0x5021 1 7 (-69516507891579) (.close 10 0x6194917461747164975497835471735197417621) (.close 26 0x54a995a7a475a781a490549797a5a175a083a052a781a281a375a175a352a781a281a175a7819540a18580328571547182719741))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32000 in
private theorem box29668_1_gram0_checked : box29668_1_gram0.checkToFrom row29668Orientation.signs (fun _ => false) box29668_1_start = true := by
  decide +kernel

def box29668_1 : CoherenceTree 11 := .box box29668_1_gram0

theorem box29668_1_checked : box29668_1.withAngles row29668Pattern row29668Orientation.signs row29668Cuts
    (fun _ _ => false) (195937194194333, 196796924326324) = true := box29668_1_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
