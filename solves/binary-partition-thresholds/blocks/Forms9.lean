import Tables
namespace AtlasPartitions.Higher
open Pat
def rules512 : Language := rules256 ++
  [lit 36, lit 132, lit 516, lit 2064, lit 4128, lit 26, lit 56, lit 88, lit 112, lit 180, lit 232,
   sh 1 (odd (sh 6 (star 1 (lit 1)))),
   sh 1 (odd (sh 4 (star 1 (odd (lit 1))))),
   sh 2 (odd (odd (sh 7 (star 1 (lit 1))))),
   sh 4 (star 0 (odd (lit 6))),
   sh 1 (odd (sh 3 (star 1 (odd (lit 136)))))]
end AtlasPartitions.Higher
