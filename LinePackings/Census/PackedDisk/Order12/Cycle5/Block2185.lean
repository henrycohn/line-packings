module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2185

private def images : List Nat := [
  0x202ca7185464910146f53008e4494c20048b315479e3340804ac24a79db712215200d37598a01156408d3655d001154408d664dd001196408d572e1212217200d574d8a1229101193559c6122d101193555c620048552ed79e3320048552f279e2c8a8807da82449a764eb72004e3410a4080495deaa44ed93ef5408103308a85eb34080e3308a1225701191551c6646f52004e3490a122970119154dc64080485eaa79db34080495eaa79db065a752004e3410a51002a5de8934f11008a44af479db08246baddd23008c232d33004f5511085e465d5c02312371a15100936594872c69bd60c200d272c69ada0c200d23009012297935ea011d66285034914b38804cea68356301196a284e341123008e50917836541008a71a12436f5a28808da42435e7a28808de42435e784af54080e3308aacaeb341c34b080b524f121478b080a32d1011477c902a4aef121478b0801008a71a12436b65091401191b4dc650916011d365606452ef508123408c732d5200503490a12a9701a0d449c4652f32004e3410a01193b284e341143008e509168365400912819ca232d5509143009664dd0755844de003496312996200d444a0e200ce12ad3646884095401a0d95dc422a57100d1651c83008e122578368a1008a34254436ee011d5628503491612a97200cd44a0ebd1ab34a034b880b3271011477d10263ab3011478d90200914819ca23277819d70090d95144b284095224624ef01a164094e2329212a97200d2441cca284095e24624ef011965090e34254a284095a24624ef732b7200503490a0119511a1772e48b28807d242441a7b28808d242435e701156119d3656080119611a1572e4892040bd1e4544ed20048b2a8d79e332004862ad479e33610029da2aa3ce93008c83ab348d7701154309179360e9b8804d6e6835633008cb3a7148d7533ab3100916594833af510093645488b0804cea675d63b30804c6667556340804bc9eaa44ed40804951eab44ed20048a29f2bb4f1a28807de42441a733ad3100916514875a69011878d14281804ada6e48d6d40804acaea89ded40804952ea89ded342d3100897518a12257300915518e01196119d35d60812217300925518e33ad50090d84944652f1011477c90271804ada2c48d7312257300945458e408049c2ea79db50115411991b4dc84080484aea79db565a71011477d102342b3100897598a122973009154d8e33ab70090d8494451002b51e8934f1510029d9e8a34f11008a8225479db792040adde4544ed]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87400 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 7, 5, 1, 0, 2, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87401 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 6, 8, 7, 5, 1, 0, 2, 0, 0, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0x2cc984199ef42d7188ba09c3e4ee49392b5272579e376c4193108f45282d71823cdb5022cca888268f19239f27fa42bf80857d742d7160ba09b3e4ff2754254ea8121e37a14192ce7540982d7159d4715022c4e625450c4a8b1f27e53aa14e7540f0f1bcd1d50a93aa07c16ac84ea3949c464c312b26625654d0c689b18b73431a06869a0ccc7e9895d22e4f445990b0933e091a1841f3d2e5c9e8cb321695e76a0b439c2e7adc990f294218e2643ba16b8d45d04f0e93431a32b2499ec88d0c3908ddc1f3d323a4d0868cad0cc5400b43a62e7ae4408ed8a11a01023b4204e344c30c0813ac0926c61c69d4333da05ae2d0940fe124d8814ca70299510731980a654014ca9829a570534dc0457ac00c728018e6),
      (16, 0x2e4ea8599370933dd91a18a1f3d345c9d54ae96195d2c40b43aa2e7ae8b93ac26a6802675a296a8245d0511f2773)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87402 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 6, 8, 7, 5, 1, 0, 2, 0, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87403 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 8, 7, 5, 1, 0, 2, 0, 0, 6, 4, 1] 2 1 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (11, 0x96a15d659772cb2e85965daae5ef95cc032aa438531422204ec545703a71924)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87404 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 7, 5, 1, 0, 2, 0, 0, 6, 4, 1] 8 191 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0x64a80ec51b76d3881afd0631f8c7367cee56e04ad75306aea60ac94bbaba984575307ad91dd5d5055addb953bb7ca776fb4eedee95d84d2bb0855773b4aec2955dcfaabb9eb1b34d5d9e5d9297639544faecf315b27e6b64cfd5e8dda84a034e8f769d1ef53a3dca5466f4a8cd95522552a33855489744658a82ade5055bb64a5dae5513a82adecfbe219c4def36f5e661274b146f6979c212b73f07e2ed4972449180385c494e3a9e64699618b9787172ec2269cbc3bbc385a98b05da4d929d1c054c77e9bdafd3899a53ff3e68e764a80cc51b61efacaafd0661f8c80f3a381d9351bad96870c2d8c94bc1caa26b8616d6e5450d90e75addb9b4a7e866c574c950218a36bb062aa5fa0c43f18e1731582dc088),
      (96, 0xea0ee3ce1e43a8374f109dee912fdca3e7039512f386e2e213b3ca3e3c14ceef109d8cd6e839adc6b85a3166b742cd6e37bed1d63539d6ea66ddb4b558aa9a31552f62aa6ac554cf8aa9771552d62aa69c02b4b8a9f8f153e8e2a7e4c54fc58a9f43153e7ec9ddec02a5faeaa735d54dab9808d43158ae609748d79691ae7d235e3a46bd348d75e91af3d0260da04bf740982e6b6d3cd6d2f9e863335b6a66b698cb43bf8c472f208ca631365c554478aa84b155126198b8c331398662ad38c8f6015e075b6bd7fdda992975b95451bcebff172ee62e5cbd5e8dba84a4570f74eef976b25405628dbd77cbb17e8338fc64179d172ec9a69d6cb4db712764a5dee55142d3888c5c93db6e234d6edd2e1ec95b711b),
      (29, 0x748a02e51f49dea0939c37af10aa2e912fbca3e6f956f77386e1e21539ca3e3b956e7f10a9be91301ca3e7b956f87386e3e21505ca3e47956e8f10a81e9140fca3e9fbd6faf386f6e2150dd2280f947d2f613c5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87405 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 5, 1, 0, 2, 0, 0, 6, 4, 1] 9 30 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (1, 0x78864e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87406 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 1, 0, 2, 0, 0, 6, 4, 1] 8 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87407 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 0, 6, 4, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87408 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87409 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87410 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 2, 0, 0, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87411 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 2, 0, 0, 6, 4, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87412 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 2, 0, 0, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87413 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 0, 0, 1, 2, 0, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87414 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 1, 2, 0, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87415 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 1, 2, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87416 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 0, 1, 2, 0, 0, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87417 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 2, 0, 0, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87418 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 2, 0, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87419 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 1, 2, 0, 0, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87420 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 2, 0, 0, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87421 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 2, 0, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87422 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 1, 2, 0, 0, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87423 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 2, 0, 0, 6, 4, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87424 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 2, 0, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87425 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 2, 0, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87426 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 2, 0, 0, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87427 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 1, 2, 0, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87428 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 1, 2, 0, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87429 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 2, 0, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87430 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 5, 1, 0, 1, 2, 0, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87431 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 1, 0, 1, 2, 0, 0, 6, 4, 1] 8 223 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87432 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 2, 0, 0, 6, 4, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87433 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 0, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87434 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 2, 0, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87435 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87436 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87437 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (2, 0x3c8561f91685)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87438 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87439 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2185
