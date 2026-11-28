module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0366

private def images : List Nat := [
  0x38468209592982980ce2228c5401212206255cc521f2a36022acc08190204aa453da89004a21a8c74242718158112b6aa28a3e422b4c0809c604ea44ada0918487121462a15019c414d8a40200338829b14804002410d2531c241804639519d68f449b01156600946011d062675028c243e512b6b48aa4f408ad30206408149114f6d22454d804b8c2009845466f3a6a0891536012e30806408128114f689c4019486525065440220ca941c0220467416dac80461853a2171789040195063e55338801298895220238c2ab10b9c404408d0539b2a0088119d062e7594002410d4531c024102aa8cd93c0472053819756890a202503328f011c8146a65cdaa11006649c98d512855ae11566048440198a72634689c604e044d572a11516012e309a271811a9133592aa945804b8c274c04608d45220ca008e30a704290271811a91736ca246500a71848120803314e8d24e9c2ad418aa100065090c2526e8204e3027022ead120068115473254130c07cc898ad14849ae11566038c81021522a4d84802410d4531d0130c09b889aac40a2891430ef946646500a7184864c8ea015030902700cc2428a44853019847514880900228d0931d4120c0231ca8d2625180472195848cc1008872a50a9a001208e92994140067111462a5074aad418aa102064081271154681820110654a0e0448c9014e30900320408388a934409208f828eda804c3022e2266b010c2439905ce92a220d708ab3004042891930efab84c302352266b8cdd56a0c55080e320409408aa34408208faa8ed9804c301f32262b68a0604ea472573051848a54f38dd5011868284890a040194873292809c604ea46256e310026510a9456271814991914a66c20291129e764d440522243cec9808e12a0645013611ca14688351b0919cb0112324e8c4b80b8184291006521cca455101182a38c8955b0919cb0112304c467119042a92050c27b5112ae54740cc580891d64e8198b01123a30047095032240138d0612b34a98e01202548c8a25cc2029312a275300470a90322406408e30ab24298e51014989113b0949a5c05c0c2a458404d2672c7363880aa4d058c8c54e8072046801823389482152019d0a905362902400d0549c46500e11a046490aa518e202693416301848911d1532938b080aa4ce58d94510128890f380823414c921f4a494813220238f4628809444879e54510107890d3d64a2020f121a7,
  0x4a7181481192419c81025022a8d9a48ca01ca11a00240c2ab90d5cc4871814991915808e30ab34357165040220ca941d0a804821a4a63804820559196d7890a202923322f1218404e865c5e024102ac8ce5b40482053a99cb6d600338829b148ac002410d2531c0155c65cda54c440a20cd7c96588050321b579573909c60560462575138c08cc8c4ada281815911c95d0440198a74d31a4002410d2531c87caad808ab301c62004a622919ce245500c408ce64c8aa01c811a00151c68b1734929154982410067d62a93048200cf00a0644dcdaac80131c6992154aa9122a4062046749e8a2850200cd120803314ea464032848612547404a3008e4329094a2aa3048200cf6188012a8893e2021848732155cc1122a40620467004e302332312b546547a045698009b089ab86b8184c3008e42eb0909460118e4ceb0245949b80959848a004a21a6c741e2818159112b6824e826a419d8aa9880129887c66a99195701303084c3008e82575934c81029222a2f039844ce833c5448aa936012e30a50019c41558a4015030a8e44984140803314ea49007288ca0a32418115119413e48350136113158cef04c467209582980a89103126e6280440952351ed8552464c0e508d001942450928b1c241006629d38d10650814911917b0c40095443e33]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14640 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 7, 4, 1, 0, 1, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (29, 0x21679e0a357687978b43cbf6c1c6bc60e3633851b48834cdf80f645f0c84d7059a03c28da6e1319040835430318ad018c7ee0f5c15062ff3825084416958c09422a0329328152b8c0a95e2054ac90329318152b90064f4a01279f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14641 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 0, 7, 4, 1, 0, 1, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (45, 0x41813b24bef891d0c04571a36458a1b15c68e10a19f48302723981301cc0988fd5d6c78ce783c461013b68a0e604bc76cb4839812e098a448dc49005f0dd0347d341a3e9e0cd5ea862af2231579218abc98c55e40262afc29804617c2e60a600b446a5bc23538311a9c208d4e1426291029805917c3730b09174571b04297ebd13b83208d39d84b17fa234e77)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14642 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 7, 4, 1, 0, 1, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14643 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 7, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14644 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 3, 0, 7, 4, 1, 0, 1, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (15, 0x15dadfcaed6ea5287af2ab28613d7358a50f643b5b1a28322214116009eb9b04f5cd91b87e3934bb789630d04b1806)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14645 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 0, 7, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14646 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 7, 4, 1, 0, 1, 0, 1] 7 95 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14647 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 7, 4, 1, 0, 1, 0, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14648 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 3, 7, 4, 1, 0, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14649 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 3, 7, 4, 1, 0, 1, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14650 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 7, 4, 1, 0, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14651 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 7, 4, 1, 0, 1, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14652 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 7, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14653 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 4, 7, 4, 1, 0, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14654 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 4, 7, 4, 1, 0, 1, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14655 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 4, 7, 4, 1, 0, 1, 0, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14656 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 2, 0, 1, 4, 7, 4, 1, 0, 1, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14657 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 1, 4, 7, 4, 1, 0, 1, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14658 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 1, 4, 7, 4, 1, 0, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14659 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 0, 1, 4, 7, 4, 1, 0, 1, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14660 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 4, 7, 4, 1, 0, 1, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14661 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 4, 7, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14662 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 3, 0, 1, 4, 7, 4, 1, 0, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14663 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 0, 1, 4, 7, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14664 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 1, 4, 7, 4, 1, 0, 1, 0, 1] 6 47 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14665 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 4, 7, 4, 1, 0, 1, 0, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14666 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 4, 7, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14667 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 4, 7, 4, 1, 0, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14668 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 7, 4, 1, 0, 1, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14669 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 1, 0, 0, 0, 6, 7, 4, 1, 0, 1, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x50ae8da85746942ba328f2d8750ae8c285745d42ba2ca5876452c3b1a8e0500c23fde611ff2308fd5a547c99204abe92268349134224095711e60c2a15ce850ae73a79672d42b9caa15ce43ead76a1dd6b8b84b4e9e59d64ec0d726df378fab3009981442e12d41e8a2cd2ce24290255b4812af1847fb8ec3ad0951f424913459848109244d18902561308fc023cce9d14b6c48d210844b38e2259c6d14b6be61203a44b38d21db8a0c2407a876e272e131d97096b4c23efe8411fd4105cf2082e80e44c707928a23c95a49d97f28e44c6c810da439135c1c898d4fe164a7d1b653d15b89e4e858ec7f6c75819839135b9c00c08de0bb46c02373506241a40670cc1e00660f033212d498480f8c84b566425aa312db21848104bf02825c25ab2d0609168304cb2031059018b),
      (14, 0x11e60c4a15d254799e1a85749142ba46a15d2250ae8f285747542ba385c262e5341cd29a0e653302b85c2630)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14670 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 1, 0, 0, 0, 6, 7, 4, 1, 0, 1, 0, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (36, 0x57a42eaad20b9569062af485c55a414aad20b1242e72af485b55a410aad2099569046ab482855a412aad2079569040a90e3255a41eaad20f968734092175d590b7eabd21815e90feab483955a41dac0e68d56908caf485f55a41b2ad210d569070ab48455695152ad20d5204266a90e74)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14671 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 0, 0, 6, 7, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14672 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 0, 0, 0, 6, 7, 4, 1, 0, 1, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (34, 0x1901484c421b2639512b108e7d3c3498ce2f3d50ae74b1ca8858e545ec42010668b54b345aa9943e9eca1f5064057e3109ced8e56fec43923618d4bb042a8d821548b80cd15f99dbaf46651701914b80cc65d84852ec24e57018f8b80c7e5b8465adc23396e11d2b708ec)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14673 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 6, 7, 4, 1, 0, 1, 0, 1] 5 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0xd00bbd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14674 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 6, 7, 4, 1, 0, 1, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14675 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 2, 0, 0, 6, 7, 4, 1, 0, 1, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x8d3445c953f764a9fad254f9d91bf21409fe3e40a0c0d9325d6c9922c79f94a3cfcecf623198e8a603a98079d4c03b1a68094796c342212de11096d0884795343d329a1e96050bac8f30607ac1cd459747a2cba4b1856ea8b1ec4458f65228e16cef7dd1892d8c44206c1fe65e2fa2d09879531c30aa88f456b6f8375e80988223cc17deb09270a6da1822d5a42212d60edb607d5ac08142ffb68d98608b5a8a6840d4dbe351f565ba050c00da36623d1453a59c38a026232d01108680918be0dc3dfe3ab6f8370e7e0d40be8b0f8f26a70f837837b1aabbd60bb5e6fcdaf0863977bf053c2191ddefc16da35d9760d67ba98bb9d00c8ee702d87288af394458dc46cd8e23668711b34b88d9adc46cd4e15bfa709e4fb79efb1b90b68da366b6c98c4b5d9661aa062ed20357),
      (48, 0x844235c09fd1604fe8d1a6808813f9a409fcd5f0326f08846978375b3c1bc5204febf027f6c9b3670c95408a04feb71081c38840e2c4206c66aae0f3555f39aaaf93e064da210388f06eb5783789c4206ca6702a87a259d98904dcc482763a28af20505890282cc0504b9f032e8f81975978c8523cce965b08e72b8a63943db63c1bb21e0dd92f06f2578379349d11ce40a0c4ea62ed)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14676 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 2, 0, 0, 6, 7, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14677 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 0, 6, 7, 4, 1, 0, 1, 0, 1] 4 11 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x9029564953e7240a5555c36d3b29cbd58d4e66c073191d14562ba92f95d4980aea4bc575264279da493ced29f06e64761bf87d163d93ced21aa0623390388ac192bd7cad42b064655b42ddae0c46560c996b0645f5b4cceada17256d33627e52ff5b4ccaada66a560c942b0648457514aac1929560c918aea292f81929ac1927560c8f2ac9c565751402ba8a315d4516ac9c4457513e8e8a2ad59385e40a54b3f39be7b11b447452fe945cf14a2e77a51733d508c22945cd94a2e6ba5172ed4e1956a30ca74e823fa5173213cf5e9fe65defa2d0a3d15b23e0dd2e7e56334c2519a5173dd28b9ea945cdf4a2e6ea51731524e2be9271634938b0a32cd929a104e8af55943594aa0c336b690220f451609670cb9f959cbe0dbf1fe3ab13a02f99e0776cf03bba7405eb3903b7),
      (38, 0x2e0c5296f2bb5ada664d6d334db264435b42da753172ba98b9234d11d6c19f5711b23b88d915c46c88e15bbd6e42d93690249b26310d931876c98bfdadf375b90b636870697c0cb5d8d4b98aea286575148b1a972c953f54aea27ed932442ba89ebe0ddd6ce8bda4f3d76279ebc388d90c9e7aef5c18e9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14678 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 6, 7, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14679 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 6, 7, 4, 1, 0, 1, 0, 1] 5 23 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (29, 0x18b55babe95e1620e09f1070537e2f21c3421eb1cade98e5773843ccec216feb64c62b06727580277dc013bf5f8bcc6f62fc37d2bc1bd9acd5e0359ef01ad17625e4bb0b72dd89796ec2dcd730e2bb987165d4421ae61da9730ed5)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0366
