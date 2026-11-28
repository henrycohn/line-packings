module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0473

private def images : List Nat := [
  0x6100e4cc4682c02429c4849878a5f2010ed50840221f262a2713670019697104f428048c9861220e01973612698b0043bd4264942201e83419250880820ce8c942201a8339f150a48610067266c010f1508cd920027c5445a66e010f16080253633415e70118e11973820023388c4426b0094c8111271c8064d31339638cd2c010ef5094c90880820ce008903498e4ac02719449b1310124a309ed441924b8041ae0694542201a8338409448a6bce993142201e8340044c59219dea12a2c01133719cc50880920d00113174c6b698066c8482be2a74d2c010f150804628c27c91053242201e8340047098a81912008c45320e4cc0c508807a0d064532010ef509934c4043bd42100ca9b6082bc0460a4a71910008c4929cc4c62c50880920ce3026d12a2f2a24c50880820ce009b3340ab4ba71508806a0ce64d2e0106b81a0b4b8043cd820124a30a2f4359150880920ce82e46201e8130046484a3c5e801232128ef6a004928c27c10d011d0119736a193508807a0d0011c650a7043551908806a0ce008c49b20e5a6714b0041adc68b132010ef50a6c4c4043bd429b92c010f1509d04b0043cd420114293208338406aa06795120094471a2964d704b8043cd829c5c6201a8128407b6468956964dc620208128047c84a3b6080126e1196d8204a920806c0ce645330106b71804819429b50f011429ba08335cc4cc041ae06010c29320853c06711029b1510312e0106b819d3818806a04a0088e3416c920804c5921adc6732062024812840440ce2ae6c0104c8c90672c40519d02a24c008869412c72c4a820809b8cc011c6509b0448808b04a3be48101b2228ef8a66c718808204a201f2128ed8226e818806a04a121ea012326198e818809204a33a6c1022a220048b0465cdc8009e8228f19318e4cc043c542122702016e33002819444b9920124a309b043880628c27c9102018e1197382004619429b910019c440a2c54a0e918806a04a100c8229f0931847024a818482018281a4a43c80719429c10d008c4921cc54402411c692991931310106b718c07414264905231409b9023422c4cc041adc6231c092a061200251206931c99b12e0106b81800718806a04a,
  0x411a70521ed018829c18a43c0221a4863a0b2300e4cc4682c0430a6c8214f2280c8c8467240411a6e5220d8a5f3010ed5088c02a323090f008869c14c7240412a32321af93d4220208330806453353ce30104a7c8c88340412a2c3224f010ce9b04882e4a121f0019a51008c8cdcb49d636c8d02bd008a8487c806694136a8c27951004d31230677a8023408e6c9690262c010ef508023388c941698cdc6201a8128c0121f262a251008c8a9c999c40229f262627100d04498e595898c8043bd42]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18920 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18921 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (28, 0x12219c2443ac48e6f091ce411af50076e2443782885a18053ae01e6b143b1f80763ef0da554196c381351005ab600ad3741233482258083e95806adc80a75ac14eb782696303b61e0551300767f0070c4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18922 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] 3 6 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (34, 0x9ed1e93daa127bc0a535ba4a2b9c13da3927b53a4f780098376129739242dda471c583b1f88764040ecab644bc2486f12101e24203c4e3fbb087ad0e8e99001cb4e2397724731d00dcbf41abc043214ac624de0bcb4c163c042a2fd0505a60989bc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18923 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (39, 0x6b68dcaad3e155dd52ac76c7e6844f8d1b9ea3d93d476c2c781458f001e255b3b2e70745ba4e637619d0eb33b9c870b9e0ded071b165e01db1e68bc14d17681ada412abbd4685d08cf3561563be3253ea63a96cc355d17a7292eda0609a574b73be9621e001da0057d16caad46155de9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18924 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 3, 0, 3, 0, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18925 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 3, 0, 3, 0, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (88, 0x3d3bf088b63dacd11b59a0e6a52cad4a584f4efb9e9df65b59f0b6b3d16d67b2dacf249dcf0d3597974ee4ab1a1d5d4740d0bb0842c803397a84a54408ea6e99b67332a9ce64ddbcc6b399893beae9de95d477cc3a7d581681afe7294a54b6bd878174f0eae9dea485574b89ab0154c4086ed010b250b6b3e96b3ae2ca7da5868b6ae684d58d2088577910ae84ab5b7d52b9da987105252c6a25b91414ac27944c4e54729ca8e1376a726ed904a544298b9791cc3925a7f9445b2063a970c3412a129df40d47294a9712952c21299f49dcbe93b97921412a397e2464cde8b9fe5116a702a98b31d4b063a8850ec4fa1d7e243b0e484a6890548ba06a38)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18926 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 3, 0, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18927 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18928 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 2, 0, 3, 0, 3, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x1b0ba23616ff)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18929 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 3, 0, 3, 0, 4, 1] 3 5 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (11, 0xe9c160ab1dab9a56272c3cc6b68d1c573cb856e06fad5ed85cd5b8b63b6ecc8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18930 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 3, 0, 3, 0, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x1dd66e3c1e187652a4eeb3a9d94ad3aa9d2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18931 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 3, 0, 3, 0, 4, 1] 3 2 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (11, 0xe587b5294d9bd944d4a535e949d85293afbd4b4e790ddc94a99129531252a60)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18932 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 2, 0, 3, 0, 3, 0, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18933 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 3, 0, 3, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18934 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 6, 2, 0, 3, 0, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (26, 0xd6d1b42da102ac76708c018ab1d939a4ee72c3c86b68ce0d3edc1071135b44a5569d4aaee81563a96faf6b031c500ed9ec01ba77f3b04e693c40eca1bf9d887ea556fa63780ed9f3e0cc3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18935 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 2, 0, 3, 0, 3, 0, 4, 1] 3 6 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (32, 0x7759baf0725a2f11cbbaceb8ec1051aa465294dab99ef9445a9119c1d5116a3b9a52172c3d71788ee28b6cbd944b893c2094a979ccf7e399efb4850168ba01221432c01bf98037f08762790ec383c1cce87669af52d35e4369c317fe)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18936 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 2, 0, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18937 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 7, 2, 0, 3, 0, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (12, 0x94b0b694a8964afc9b2985b932e75257e31e0fc9c8d73a35b49121a8963cd243c1f8c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18938 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 2, 0, 3, 0, 3, 0, 4, 1] 9 510 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (43, 0x88b645e0ea5bc1d4a4a5447259ba24b36fa1185f9e564d322f4a79590c966f096b66af075f64b36d9563c57d31d0fa639de0fbebc1f7c2ab51af07484d6d234e9c579b54ab35aeba73500cdaa5398544b322f8a645ee4d6bad9917cd322f826150fcacb6e9596d72e63e1f4c733e98e596b7452d6e79e0fbd4acb6d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18939 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 0, 3, 0, 4, 1] 8 38 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18940 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 3, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18941 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 3, 0, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18942 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 3, 3, 0, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18943 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 1, 3, 3, 0, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18944 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 1, 3, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18945 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 3, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18946 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 3, 3, 0, 3, 0, 4, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18947 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 3, 3, 0, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18948 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 3, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18949 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 3, 0, 3, 0, 4, 1] 5 20 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18950 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 4, 3, 0, 3, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18951 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 3, 0, 3, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18952 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 4, 3, 0, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18953 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 4, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18954 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 3, 0, 3, 0, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18955 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 3, 0, 3, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18956 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 4, 3, 0, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18957 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 2, 4, 3, 0, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18958 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 2, 4, 3, 0, 3, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18959 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 4, 3, 0, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0473
