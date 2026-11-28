module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part16.Row29668Data

/-! # Gram checks for row 29668 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


private def box29668_2_start : Option (Grid 11) :=
  some (angleStart row29668Pattern row29668Cuts (196796924326324, 197226789392319))

def box29668_2_gram0 : Tree 11 := .split 21 0x703221303210215391432130321021532130321021303210a49661949764715321539460926021303210 0 7 (114606748568509) (.close 39 0x817671947184817486939783913284918471986173519831867092709740713076207320921032108693987391632153867261726072716270626352827165709760764071302130762073203210) (.split 1 0x5021 1 7 (-68980315563751) (.close 10 0x6194917461749754978375325471735197417621) (.close 31 0x54a995a7549797a5a475a7819741a490a175a083a052a781a281a375a175a352a781a281a175a781a1759143a78143519540a18580948571847154718271))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32000 in
private theorem box29668_2_gram0_checked : box29668_2_gram0.checkToFrom row29668Orientation.signs (fun _ => false) box29668_2_start = true := by
  decide +kernel

def box29668_2 : CoherenceTree 11 := .box box29668_2_gram0

theorem box29668_2_checked : box29668_2.withAngles row29668Pattern row29668Orientation.signs row29668Cuts
    (fun _ _ => false) (196796924326324, 197226789392319) = true := box29668_2_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
