module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part25.Row35042Data

/-! # Gram checks for row 35042 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


private def box35042_9_start : Option (Grid 11) :=
  some (angleStart row35042Pattern row35042Cuts (198086519524310, 198516384590305))

def box35042_9_gram0 : Tree 11 := .close 85 0x80a990a880a4a084a06464a264726072a28182714251a490218064a742a752a671a470a4a274a062605282a1a2814251a49052a6a276a593a19376a2a0626052a28191a852a6a185a365a593a083a28195a863a8a365a593a193a35295a863a891a8a276a593a1938653825376a26372a352a28152812180325095a891a8a2769853825376a2528121803250954073856385a185a583a183825354815281845195318031503121303210

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32000 in
private theorem box35042_9_gram0_checked : box35042_9_gram0.checkToFrom row35042Orientation.signs (fun _ => false) box35042_9_start = true := by
  decide +kernel

def box35042_9 : CoherenceTree 11 := .box box35042_9_gram0

theorem box35042_9_checked : box35042_9.withAngles row35042Pattern row35042Orientation.signs row35042Cuts
    (fun _ _ => false) (198086519524310, 198516384590305) = true := box35042_9_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
