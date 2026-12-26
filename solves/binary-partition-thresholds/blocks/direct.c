/* Check the examples directly using truncated geometric series modulo 512.
   Zero entries in the table mean absent through 18000, not global avoidance. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
enum { bound=18000 };
static uint16_t a[bound+1]={1};
static const int samples[][5]={
{11,0,0,0,0},{23,24,0,0,0},{25,12,13,13,0},{47,52,0,0,0},
{95,104,104,0,0},{191,208,208,208,208},{207,224,224,224,0},
{335,128,0,0,0},{383,416,416,416,432},{415,448,448,448,0},
{521,1056,0,0,0},{545,1092,0,0,0},{671,256,0,0,0},{1295,520,0,0,0},
{8737,1092,9284,17476,0},{10271,4112,4112,0,0}
};
int main(void) {
 int c=0;
 printf("colors 64 128 256 512 (zero means none through %d)\n",bound);
 for (unsigned row=0;row<sizeof samples/sizeof *samples;row++) {
    while (c<samples[row][0]) {
       for(int k=1;k<=bound;k*=2)
         for(int i=k;i<=bound;i++)a[i]=(a[i]+a[i-k])&511;
       c++;
    }
    printf("%d",c);
    for(int j=1;j<=4;j++) {
       int i=1;
       while(i<=bound && a[i]%(32<<j)!=0)i++;
       if(i>bound)i=0;
       printf(" %d",i);
       if(i!=samples[row][j])return EXIT_FAILURE;
    }
    puts("");
 }
 return EXIT_SUCCESS;
}
