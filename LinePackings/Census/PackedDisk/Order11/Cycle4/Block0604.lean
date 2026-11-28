module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0604

private def images : List Nat := [
  0x40814911506bcf2102b0221cb69cc0241ca1524868048229c695191941c813680228f0a39026c80451c02400d2541c46080482186955cb3004e82892ab122019487125464404608d454248780409208a835e7008128110e5b4ec050465121243c00608ca242487808a1218ea48d09c10e336a022c6684802ab94c2248062a46155e88091201a8a8388c019c4620548aa50ab9026c80451d80711461522892050548c0a308e809c89181451180348028394c22402829060498470048540c09308e00184518527a2024029222a0d79e127204da008a3900a83846aa64d742a0248cc5090a1028c321d38940613888832755900a730469a61512814411927c4f0aa1c66cc0458e12438cda808b1808e1198a95111201ca618548a24054804409d033410438cd9808b18082a310a74e270104c72150acce0839026c80451c00009040396663a9161973011239d1ec32e202246ea49865c40448c00208cc5424878046221cc951518ba8c32e60224749bd865c40448d4403248151c68184063904a455293a8c32e202246402848a325033a91730cb980891a880930c2a3d100100a618527a20074d865c40448c0411a8e9c52b68086152517356912080942ac5bce2019cc22a698d4c201248851ed588c02519193d2b11006a2a514bda022a826191074c489540a219cc8c1cc99802595140119412906849f4510126450f38c801218672a33a808aa0a4833a0d055849b93138d71a3ced9a8a81023579db3515020010234954695f18cd235d5c56980e34268009a55513358db4815e60266b1b6b02bcc0628809522879c6c752260096544a4a202147a1a7181440424f434e36008a138c8942a2200cc42a938bc44019489522f69802411cc5523314112700cd2aea03090e232ab9c63348d74715a6000467208a836550008a130c883a609a46b8b8ad3000012086629f1988c02320ea4d2b1180463a748a5623008ca464f4ae802284c3220e9c848a0206231cb70804519148c9b212a804188e834c810290929ed2c002410cc53e934004a219cc8d2662004a6524f8a4440198aa4d3179880129cc9562902046811556c9e2200ca4424fab44a202889322f38806611c854a1530804431d0acd602004a3324f8a44601188752335d0489014433991138c0a426c4acb512240510ce644146126e4c4e35990204a1553da5130c0a41ca9a4a26181474d514958ea48c012ca88098604a9153d25,
  0x74e0c32ea022474939865c40448eb1730cb980891ce8e61971011238d1cc32e60224608b9865cc0448dd4830cb980891ca8e619710112303a0c32e6022460939865c40448e35730cb980891bab06197301123a4dcc32e20224609b9865c40448c04130c853a748d1d061973011230104a419927d220039865c40448d0290095831c65ba06954025950d202424519071974839026c80451c04a08d253a086ba8684c025950d038d09804b2a1b070ab2019a55a60834aa0134aa7805001a487308a0104e620d49c170909d4019a55a48061854722505900c11a8a8490f001402204e819a0009d0019a55a5d061a4405102555cc340809204aa39868101240940730d0202481280412988a3a7138040920d053da50014241010699ca13004a221233e13438cda808b180c4129d0a490d2014c9205471a08941427d00461cc07090c24a8a8880833944a4d9162a8022050919e011206521d593650438cda808b1900e12a06a490d20182538d49220a15004921d03354262244055e68205201a8a8388c1201451a4c8bcb0a21c66cc0458c04331c25553388082a28cc93e290104c519d48cd24030ce50a9044ab07204d9008a3808a1228c940ce4095091015699d0121d52026b330025220404da67004623208a494f]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24160 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 6, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24161 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] 4 10 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (17, 0x101e3c08226583d76041ebb000c1ccb0621ad82d858416c2c0082cae01917401c50cc0a214c0510a80288538042b18063f2c010ac5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24162 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 5, 6, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (29, 0x31442f1915bd8c501fc5d09402d872e1520428a4bc7c4f0716252b891295e103cf8141e7c0c0f3e07079cd383ce6a01e7352221b721095a887ce81c3e34fa1c0ad70e05bd068442c3424661a12520c05ac858a0342a05b4130b59)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24163 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 5, 6, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (64, 0x18a2181915710c4ab786255ba30a6b28890050448076433807219c0290ce018867010433803219c0090ce008be704e5f38292f9c1410ce0248670085f38262a918995cb99cae5cee572e782ec11f95cb974b70ca6572e6b2cc32a95cb9b0aa46104337a220953214c9db4a64ed853276e2993b490cde84a64ed03d03861e81c38f40e14a204ea51027828813c94409ec9c67684c4396260e93928446c94247c492b6923135a10ce02c8856dc43380a208d440f80b2c7a07263b02c61c8a5d0dc49506e24b0350b89)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24164 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 5, 6, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24165 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 6, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] 5 22 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (17, 0x31408007aebf03d75fc6456c26763b314958a8a8b520105634082b1b0414478042afc0a213a05109f0288520042ae8021578010abd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24166 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 6, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24167 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 6, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (30, 0xe8583c5327902993c894c9e48a64f285327952993cb14c9e28a64f1653278c3a161b1a44364de3a346f438e36a57a9c87328a64f765327bc2993de94c9f24a64f9471253134891a1a44430de3a466d3db83599d79a44948d2246669110b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24168 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] 7 30 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (6, 0x105042010ac43e0d641e8a400f21716760b98)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24169 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] 7 22 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0x20c2e310014f47e0ce8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24170 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 1, 0, 0, 0, 3, 2, 1] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24171 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 0, 3, 2, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24172 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 0, 1, 2, 1, 0, 0, 0, 3, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24173 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 1, 2, 1, 0, 0, 0, 3, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24174 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 1, 2, 1, 0, 0, 0, 3, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24175 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 1, 2, 1, 0, 0, 0, 3, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24176 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 2, 1, 0, 0, 0, 3, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24177 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 2, 1, 0, 0, 0, 3, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24178 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 0, 1, 2, 1, 0, 0, 0, 3, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24179 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 1, 2, 1, 0, 0, 0, 3, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24180 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 2, 1, 0, 0, 0, 3, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24181 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 2, 0, 1, 2, 1, 0, 0, 0, 3, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24182 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 1, 2, 1, 0, 0, 0, 3, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24183 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 1, 2, 1, 0, 0, 0, 3, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24184 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 2, 0, 1, 2, 1, 0, 0, 0, 3, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24185 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 0, 1, 2, 1, 0, 0, 0, 3, 2, 1] 7 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24186 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 2, 1, 0, 0, 0, 3, 2, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24187 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 1, 0, 0, 0, 3, 2, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24188 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 2, 1, 0, 0, 0, 3, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24189 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 2, 1, 0, 0, 0, 3, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24190 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 1, 0, 0, 0, 3, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24191 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 0, 3, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24192 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 0, 3, 2, 1] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (5, 0x8c14e4458fd0a203a0d0c0128850190)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24193 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 0, 3, 2, 1] 5 30 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (18, 0x1423f44a11fa3508fd227c7c893a3f2c971f9d4d8075a642f812e3f3e971fa04a8f90a4c4cc526262493132d478fca2402cc51e3f2a8b1f9e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24194 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 0, 3, 2, 1] 3 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0xa2910b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24195 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 0, 3, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24196 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 0, 3, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x89319c42897ae2259a10f4dbb86ad20c289982106386f425de7db8c6bd0977e0cb074eb1c876112fd410259e040ad4a4024f75a660bb97d75d68542eb320d59c0de400bb6de84bceff67f37e89b0bed7cf9f25080f626f07a12f33c81aade40dfeab07e6520128bc0be41dce340be800e76a5c6ace064dd6c3cae906635683732ac1fa9ce01b0a4025f728a19b8c0399c09fb6da0e6b6a12f0b7e0569a84bc6d149486ec04ab6146e55c8674d1494959c0deac540b9b453fcb381676a12f735097b5b0d900d659036a12f6345a395a2d38ed16908690a7bb45a4e59e2e6acd07c26583452ac1fc1920cf0c6008e628f64b0899e54804a0be7eaa60bc46afa003578f96ab962535db8bc2e589656ef3dab5816b59c0ca2c5e22d5cc4b4ad06e75583f5aa056314c3ddaa4025e),
      (44, 0x8eb6e3c75b6ae6af8db33816d99c0d54c1c459844ddac22678831c3bc18e23e5e5c7cc225f962a34dc61b41630db3f2c82bd8ac0b5456069e56b5a52b5976941426b089bbd844cf4a832d993be0e494bf0d8a8de4b78a2091c0e4481c1723cb5771e5ad661137ebac52ea3adb091a6f898d37c6469be16144bc50f4db28c36f5c59de0a2b034b1581a8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24197 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 0, 3, 2, 1] 4 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (43, 0x58c64611827f28c148bb09065d7826e11863915c25ddad86dd3ac532e3adc055426448eb6f7b089bbab240c94942b5a4990d55c06c6a702fb542645a9c0be3c81ac6a0023ac226f152012953d975e984deb4a6298a4b0fad1e4649ec4dfd44913c9d19da43d15ce86af493d0548a0ab7ccfd5b9e7a0abb3a165452012ec4448d27002f736915f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24198 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 0, 3, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (44, 0xc39071e1c8391163fa58720e5458fe9a2c7f52f641ad7b20d7c28fdcdec834b063fbb2f12fdc08fe0e047f02fe3f9f7f1fd0be80cbdec8356f641a7791fb7bc8fdc5dc06e6ea0325731fdc6d073adcc7f7ae241b57120dbb8906cdbc7f0ede3f896f1fc5b78fe15b40652d42b9e8c14c5458fe8bac5312d241a965912fb2c89659644bace24d965912d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24199 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 0, 3, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0604
